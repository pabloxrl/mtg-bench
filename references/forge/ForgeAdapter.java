// SPDX-License-Identifier: GPL-3.0-or-later
// Controlled subprocess harness against the pinned Forge engine.
import com.google.gson.*;
import java.io.*;
import java.nio.file.*;
import java.util.*;
import forge.*;
import forge.card.*;
import forge.card.mana.ManaCost;
import forge.deck.Deck;
import forge.game.*;
import forge.game.card.*;
import forge.game.combat.*;
import forge.game.cost.*;
import forge.game.mana.*;
import forge.game.phase.PhaseType;
import forge.game.player.*;
import forge.game.spellability.*;
import forge.game.zone.ZoneType;
import forge.game.trigger.WrappedAbility;
import forge.game.trigger.TriggerType;
import forge.game.replacement.ReplacementEffect;
import forge.game.replacement.ReplacementType;
import forge.item.PaperCard;
import forge.util.*;

public final class ForgeAdapter {
    static final Gson JSON = new GsonBuilder().serializeNulls().create();
    static JsonObject scenario;
    static Game game;
    static int cursor, callbacks;
    static boolean explicitPriority() { return (scenario.get("version").getAsInt()==2 || scenario.get("version").getAsInt()==3 || sharedEffects()); }
    static boolean sharedEffects() { return scenario.get("version").getAsInt()==4; }
    static final List<SpellAbility> placingBatch=new ArrayList<>();
    static final byte[] MANA_COLORS = {MagicColor.WHITE,MagicColor.BLUE,MagicColor.BLACK,
        MagicColor.RED,MagicColor.GREEN,MagicColor.COLORLESS};
    static List<Integer> manaPool(Player player) {
        List<Integer> result=new ArrayList<>();
        for (byte color:MANA_COLORS) result.add(player.getManaPool().getAmountOfColor(color));
        return result;
    }
    static Map<String,Object> target(GameObject target) {
        if (target instanceof Player) return Map.of("player",((Player)target).getId());
        if (target instanceof Card) return Map.of("card",stable((Card)target));
        throw new UnsupportedOperationException("Unsupported stack target: " + target);
    }
    static final Map<String,Integer> damagePrefixes = new HashMap<>();
    static final Set<String> sampledDamage = new HashSet<>();
    static final Map<String,Map<String,Map<String,Integer>>> stepAllocations = new HashMap<>();
    static boolean allocationAction() {
        return cursor < scenario.getAsJsonArray("actions").size()
            && (kind().equals("Assign") || kind().equals("AssignPlayer"));
    }
    static void collectAllocations(int attackerSeat) {
        stepAllocations.clear(); damagePrefixes.clear(); sampledDamage.clear();
        while (cursor<scenario.getAsJsonArray("actions").size() && allocationAction()) {
            JsonObject action=next();
            if (action.get("player").getAsInt()!=attackerSeat) throw new IllegalStateException("Wrong allocating player");
            String step=action.has("damage_step") ? action.get("damage_step").getAsString() : "normal";
            damagePrefixes.putIfAbsent(step,cursor);
            stepAllocations.computeIfAbsent(step,k->new HashMap<>())
                .computeIfAbsent(action.get("attacker").getAsString(),k->new HashMap<>())
                .merge(kind().equals("AssignPlayer") ? "player" : action.get("blocker").getAsString(),1,Integer::sum);
            consume(cursor);
        }
    }
    static final BitSet consumed=new BitSet();
    static final Map<Integer,Deque<JsonArray>> permutations=new HashMap<>();
    static void consume(int index) {
        if (consumed.get(index)) throw new IllegalStateException("Choice consumed twice");
        consumed.set(index); while (consumed.get(cursor)) cursor++;
    }
    static int bottomChoice(int seat) {
        // Protocol lists deepest-bottom first; native repeated append-to-bottom
        // operations require the reverse order within this one bottom batch.
        int chosen=-1;
        for (int i=cursor;i<scenario.getAsJsonArray("actions").size();i++) {
            JsonObject a=scenario.getAsJsonArray("actions").get(i).getAsJsonObject();
            if (chosen>=0 && !a.get("kind").getAsString().equals("Bottom")) break;
            if (!consumed.get(i) && a.get("kind").getAsString().equals("Bottom") && a.get("player").getAsInt()==seat) chosen=i;
        }
        if (chosen<0) throw new UnsupportedOperationException("Missing bottom choice");
        return chosen;
    }
    static final Map<String,Integer> ids = new LinkedHashMap<>();
    static final Map<Integer,String> copies = new HashMap<>();
    static final List<Object> checkpoints = new ArrayList<>();
    static JsonObject next() {
        if (cursor >= scenario.getAsJsonArray("actions").size()) throw new IllegalStateException("Trace exhausted");
        return scenario.getAsJsonArray("actions").get(cursor).getAsJsonObject();
    }
    static String kind() { return next().get("kind").getAsString(); }
    static String stable(Card c) {
        String id = copies.get(c.getId());
        if (id == null) throw new IllegalStateException("Unmapped Forge object " + c.getId());
        return id;
    }
    static Card card(String id) {
        for (Card c: game.getCardsInGame()) if (c.getId()==ids.get(id)) return c;
        throw new IllegalStateException("Card not in game: " + id);
    }
    static List<String> pile(Iterable<Card> cards) {
        List<String> result = new ArrayList<>(); for (Card c : cards) result.add(stable(c)); return result;
    }
    static String tokenDefinition(Card c) {
        return switch(c.getName()) {
            case "Spirit", "Spirit Token" -> "Spirit";
            case "Soldier", "Soldier Token" -> "Soldier";
            case "Goblin", "Goblin Token" -> "Goblin";
            default -> throw new UnsupportedOperationException("Unknown native token " + c.getName());
        };
    }
    static void discoverTokens() {
        for (Card c : game.getCardsIn(ZoneType.Battlefield)) {
            if (copies.containsKey(c.getId())) continue;
            if (!c.isToken()) throw new IllegalStateException("Unmapped physical permanent");
            String definition=tokenDefinition(c), label=null;
            for (var entry : scenario.getAsJsonObject("tokens").entrySet()) {
                JsonObject t=entry.getValue().getAsJsonObject();
                if (!ids.containsKey(entry.getKey()) && t.get("created_after").getAsInt()==cursor &&
                    t.get("controller").getAsInt()==c.getController().getId() &&
                    t.get("definition").getAsString().equals(definition)) { label=entry.getKey(); break; }
            }
            if (label==null) throw new IllegalStateException("Unexpected native token at action " + cursor);
            ids.put(label,c.getId()); copies.put(c.getId(),label);
        }
    }
    static String triggerEvent(SpellAbility sa) {
        var trigger=sa.getTrigger();
        if (trigger==null || trigger.getMode()!=TriggerType.ChangesZone || !"Card.Self".equals(trigger.getParam("ValidCard")))
            throw new UnsupportedOperationException("Unhandled native trigger " + sa);
        if ("Battlefield".equals(trigger.getParam("Destination"))) return "EntersBattlefield";
        if ("Battlefield".equals(trigger.getParam("Origin")) && "Graveyard".equals(trigger.getParam("Destination"))) return "Dies";
        throw new UnsupportedOperationException("Unhandled native trigger zone change");
    }
    static Map<String,Object> pendingTrigger(SpellAbility sa) {
        return Map.of("card",stable(sa.getHostCard()),"controller",sa.getActivatingPlayer().getId(),"event",triggerEvent(sa));
    }
    static List<Object> pendingTriggers() {
        List<Object> pending=new ArrayList<>();
        try {
            var field=game.getStack().getClass().getDeclaredField("simultaneousStackEntryList");
            field.setAccessible(true);
            for (Object value : (List<?>)field.get(game.getStack())) pending.add(pendingTrigger((SpellAbility)value));
        } catch (ReflectiveOperationException error) {
            throw new IllegalStateException("Pinned native trigger queue unavailable",error);
        }
        for (SpellAbility sa : placingBatch) pending.add(pendingTrigger(sa));
        return pending;
    }
    static Map<String,Object> rawState() {
        if (sharedEffects()) discoverTokens();
        Map<String,Object> state = new LinkedHashMap<>();
        state.put("action_prefix_length",cursor); state.put("active",game.getPhaseHandler().getPlayerTurn()==null ? 0 : game.getPhaseHandler().getPlayerTurn().getId()); state.put("turn",game.getPhaseHandler().getTurn());
        state.put("phase",game.getPhaseHandler().getPhase());
        List<Object> seats = new ArrayList<>();
        for (Player p : game.getRegisteredPlayers()) {
            Map<String,Object> seat = new LinkedHashMap<>(); seat.put("life",p.getLife());
            seat.put("hand",pile(p.getCardsIn(ZoneType.Hand)));
            seat.put("library",pile(p.getCardsIn(ZoneType.Library)));
            seat.put("graveyard",pile(p.getCardsIn(ZoneType.Graveyard)));
            List<Object> board = new ArrayList<>();
            for (Card c : p.getCardsIn(ZoneType.Battlefield)) {
                Map<String,Object> permanent = new LinkedHashMap<>();
                permanent.put("id",stable(c)); permanent.put("card",c.isToken() && sharedEffects() ? tokenDefinition(c) : c.getName());
                if (sharedEffects()) {
                    permanent.put("token",c.isToken() ? tokenDefinition(c) : null);
                    permanent.put("counters",c.getCounters(CounterEnumType.P1P1));
                }
                permanent.put("tapped",c.isTapped()); permanent.put("summoning_sick",c.isFirstTurnControlled());
                permanent.put("damage",c.getDamage());
                if (scenario.has("observe_effective") && scenario.get("observe_effective").getAsBoolean() && c.isCreature()) permanent.put("effective",Map.of(
                    "power",c.getNetPower(),"toughness",c.getNetToughness(),
                    "flying",c.hasKeyword(forge.game.keyword.Keyword.FLYING)));
                board.add(permanent);
            }
            seat.put("board",board); seats.add(seat);
        }
        state.put("seats",seats);
        List<Object> relations=new ArrayList<>();
        if (game.getCombat()!=null) for (Card attacker:game.getCombat().getAttackers()) {
            Map<String,Object> relation=new LinkedHashMap<>();
            relation.put("attacker",stable(attacker)); relation.put("blockers",pile(game.getCombat().getBlockers(attacker)));
            relation.put("blocked",game.getCombat().isBlocked(attacker)); relations.add(relation);
        }
        state.put("combat",relations);
        if (explicitPriority()) {
            Player deciding=game.getPhaseHandler().getPriorityPlayer();
            int holder=deciding==null ? 0 : deciding.getId();
            state.put("actor",holder);
            try {
                var field=game.getPhaseHandler().getClass().getDeclaredField("pFirstPriority");
                field.setAccessible(true);
                Player first=(Player)field.get(game.getPhaseHandler());
                state.put("priority",Map.of("active",state.get("active"),"holder",holder,
                    "passed",first!=null && deciding!=first));
            } catch (ReflectiveOperationException error) {
                throw new IllegalStateException("Pinned native priority round unavailable",error);
            }
            state.put("mana",game.getRegisteredPlayers().stream().map(ForgeAdapter::manaPool).toList());
            List<Object> stack=new ArrayList<>();
            for (SpellAbilityStackInstance item:game.getStack()) {
                SpellAbility sa=item.getSpellAbility();
                List<Object> targets=new ArrayList<>();
                for (SpellAbility part=sa;part!=null;part=part.getSubAbility())
                    for (GameObject t:part.getTargets()) targets.add(target(t));
                Map<String,Object> entry=new LinkedHashMap<>(Map.of("card",stable(sa.getHostCard()),"controller",sa.getActivatingPlayer().getId(),"targets",targets));
                if (!sa.isSpell()) entry.put("ability",true);
                if (sharedEffects() && sa.isTrigger()) entry.put("trigger",true);
                stack.add(entry);
            }
            Collections.reverse(stack); // Native stack iteration starts at the top.
            state.put("stack",stack);
            if (sharedEffects()) {
                List<Object> pending=pendingTriggers();
                state.put("pending",pending);
                if (!pending.isEmpty()) {
                    int active=(int)state.get("active");
                    boolean activePending=pending.stream().anyMatch(a -> ((Map<?,?>)a).get("controller").equals(active));
                    state.put("actor",activePending ? active : 1-active);
                }
            }
        }
        return state;
    }
    static class Lobby extends LobbyPlayer implements IGameEntitiesFactory {
        final int seat;
        Lobby(int seat) { super("p"+seat); this.seat=seat; }
        @Override public void hear(LobbyPlayer from,String message) { }
        @Override public PlayerController createMindSlaveController(Player master,Player slave) {
            throw new UnsupportedOperationException("Mind control outside supported pool");
        }
        @Override public Player createIngamePlayer(Game g,int id) {
            Player p=new Player(getName(),g,id); p.setFirstController(new Controller(g,p,this)); return p;
        }
    }
    static class Controller extends RejectingController {
        final int seat;
        Controller(Game g,Player p,Lobby l) { super(g,p,l); seat=l.seat; }
        @Override public Player chooseStartingPlayer(boolean first) { return game.getPlayers().get(scenario.get("initial_player").getAsInt()); }
        @Override public boolean mulliganKeepHand(Player first,int count) {
            if (next().get("player").getAsInt()!=seat || !List.of("Keep","Mulligan").contains(kind()))
                throw new UnsupportedOperationException("Unexpected mulligan declaration");
            if (cursor==0) checkpoints.add(rawState());
            boolean keep=kind().equals("Keep"); consume(cursor); return keep;
        }
        @Override public CardCollectionView cheatShuffle(CardCollectionView original) {
            JsonArray permutation=permutations.get(seat).removeFirst();
            Set<String> before=new HashSet<>(pile(original));
            CardCollection result=new CardCollection();
            for (JsonElement id:permutation) {
                if (!before.remove(id.getAsString())) throw new IllegalStateException("Invalid shuffle permutation");
                result.add(card(id.getAsString()));
            }
            if (!before.isEmpty()) throw new IllegalStateException("Incomplete shuffle permutation");
            return result;
        }
        @Override public CardCollectionView tuckCardsViaMulligan(CardCollectionView hand,int count) {
            CardCollection result=new CardCollection();
            for (int n=0;n<count;n++) {
                int index=bottomChoice(seat);
                Card c=card(scenario.getAsJsonArray("actions").get(index).getAsJsonObject().get("card").getAsString());
                if (!hand.contains(c) || result.contains(c)) throw new IllegalStateException("Illegal bottom choice");
                result.add(c); consume(index);
            }
            return result;
        }
        int targetIndex;
        List<SpellAbility> explicitChoice() {
            if (++callbacks>100000) throw new IllegalStateException("Priority callback limit");
            // Preserve declaration-time eligibility probes when native selection is skipped.
            if (game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_ATTACKERS) &&
                kind().equals("Attack") && next().has("expect") && !CombatUtil.canAttack(player)) {
                Map<String,Object> before=rawState();
                Card attacker=card(next().get("card").getAsString());
                if (next().get("player").getAsInt()!=seat ||
                    CombatUtil.canAttack(attacker,game.getPlayers().get(1-seat)) || !before.equals(rawState()))
                    throw new IllegalStateException("Skipped declaration probe accepted or changed state");
                consume(cursor);
            }
            if (game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_ATTACKERS) && kind().equals("FinishAttacks") &&
                game.getCombat().getAttackers().isEmpty() && !CombatUtil.canAttack(player)) consume(cursor);
            if (game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_BLOCKERS) &&
                kind().equals("Block") && next().has("expect")) {
                Player defender=game.getPlayers().get(next().get("player").getAsInt());
                if (!CombatUtil.canBlock(defender,game.getCombat())) {
                    Map<String,Object> before=rawState();
                    Card blocker=card(next().get("blocker").getAsString());
                    Card attacker=card(next().get("attacker").getAsString());
                    if (blocker.getController()!=defender ||
                        CombatUtil.canBlock(attacker,blocker,game.getCombat()) || !before.equals(rawState()))
                        throw new IllegalStateException("Skipped blocker probe accepted or changed state");
                    consume(cursor);
                }
            }
            if (game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_BLOCKERS) && kind().equals("FinishBlocks")) {
                Player defender=game.getPlayers().get(next().get("player").getAsInt());
                if (!CombatUtil.canBlock(defender,game.getCombat())) consume(cursor);
            }
            checkpoints.add(rawState());
            if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong native priority holder at " + game.getPhaseHandler().getPhase());
            if (kind().equals("Pass")) { consume(cursor); return null; }
            if (kind().equals("Concede")) { player.concede(); consume(cursor); return null; }
            Card c=card(next().get("card").getAsString());
            SpellAbility chosen=null;
            if (kind().equals("PlayLand")) chosen=new LandAbility(c,c.getCurrentState());
            else if (kind().equals("ActivateMana")) {
                if (c.getManaAbilities().size()!=1) throw new UnsupportedOperationException("Ambiguous mana ability");
                chosen=c.getManaAbilities().get(0);
            } else if (kind().equals("Activate")) {
                for (SpellAbility sa:c.getSpellAbilities()) if (sa.isActivatedAbility()) {
                    if (chosen!=null) throw new UnsupportedOperationException("Ambiguous activated ability");
                    chosen=sa;
                }
            } else if (kind().equals("CastPaid") || kind().equals("CastTargeted")) {
                for (SpellAbility sa:c.getSpellAbilities()) if (sa.isSpell()) {
                    if (chosen!=null) throw new UnsupportedOperationException("Ambiguous spell mode");
                    chosen=sa;
                }
            } else throw new UnsupportedOperationException("Unexpected priority action " + kind());
            if (chosen==null) throw new IllegalStateException("Missing native ability");
            chosen.setActivatingPlayer(player); targetIndex=0;
            if (next().has("expect")) {
                Map<String,Object> before=rawState();
                boolean accepted=chosen.canPlay() && PlaySpellAbility.playSpellAbility(this,player,chosen);
                if (accepted || !before.equals(rawState())) throw new IllegalStateException("Rejected choice changed native state");
                consume(cursor); return explicitChoice();
            }
            if (!chosen.canPlay()) throw new IllegalStateException("Native ability not playable: " + kind());
            return List.of(chosen);
        }
        @Override public void orderAndPlaySimultaneousSa(List<SpellAbility> abilities) {
            if (!sharedEffects() || !placingBatch.isEmpty()) throw new UnsupportedOperationException("Unexpected trigger ordering");
            placingBatch.addAll(abilities);
            while (!placingBatch.isEmpty()) {
                String action=kind();
                if (!(action.equals("PlaceTrigger") || action.equals("RemoveUnplaceableTrigger")) || next().get("player").getAsInt()!=seat)
                    throw new IllegalStateException("Missing native trigger choice at " + cursor);
                SpellAbility sa=placingBatch.stream().filter(a -> stable(a.getHostCard()).equals(next().get("card").getAsString()) &&
                    triggerEvent(a).equals(next().get("event").getAsString())).findFirst()
                    .orElseThrow(() -> new IllegalStateException("Chosen trigger is not pending"));
                checkpoints.add(rawState());
                targetIndex=0;
                boolean accepted=PlaySpellAbility.playSpellAbility(this,player,sa);
                if (accepted!=action.equals("PlaceTrigger")) throw new IllegalStateException("Native trigger placement differs");
                placingBatch.remove(sa);
                consume(cursor);
            }
        }
        @Override public ReplacementEffect chooseSingleReplacementEffect(List<ReplacementEffect> effects) {
            if (!sharedEffects() || effects.isEmpty()) throw new UnsupportedOperationException("Unexpected replacement choice");
            // Every admitted prevention protects only its own host. Concurrent
            // copies affect disjoint damage recipients, so their order commutes.
            for (ReplacementEffect effect:effects)
                if (effect.getMode()!=ReplacementType.DamageDone || !"True".equals(effect.getParam("Prevent")) ||
                    !"Card.Self".equals(effect.getParam("ValidTarget")) || effect.hasParam("ValidSource") || effect.hasParam("IsCombat"))
                    throw new UnsupportedOperationException("Unhandled replacement composition");
            return effects.stream().min(Comparator.comparing(e -> stable(e.getHostCard()))).orElseThrow();
        }
        @Override public CounterType chooseCounterType(List<CounterType> options,SpellAbility ability,String prompt,Map<String,Object> parameters) {
            if (!sharedEffects() || options.size()!=1 || !options.get(0).is(CounterEnumType.P1P1))
                throw new UnsupportedOperationException("Unhandled counter type choice");
            return options.get(0);
        }
        @Override public void playSpellAbilityNoStack(SpellAbility ability,boolean mayChooseNewTargets) {
            if (!sharedEffects() || mayChooseNewTargets) throw new UnsupportedOperationException("Unhandled effect callback");
            triggerEvent(ability);
            if (!PlaySpellAbility.playSpellAbilityNoStack(this,player,ability,true))
                throw new IllegalStateException("Native trigger resolution rejected");
        }
        @Override public boolean playTrigger(Card host,WrappedAbility ability,boolean mandatory) {
            if (!sharedEffects() || !mandatory) throw new UnsupportedOperationException("Unhandled optional trigger");
            return PlaySpellAbility.playSpellAbilityNoStack(this,player,ability,false);
        }
        @Override public boolean chooseTargetsFor(SpellAbility sa) {
            if (!explicitPriority() || !(kind().equals("CastTargeted") || kind().equals("Activate") || kind().equals("PlaceTrigger")))
                throw new UnsupportedOperationException("Unscripted target choice");
            JsonArray targets=next().getAsJsonArray("targets");
            if (targetIndex>=targets.size()) throw new IllegalStateException("Missing target choice");
            JsonObject specified=targets.get(targetIndex++).getAsJsonObject();
            GameObject chosen=specified.has("player") ? game.getPlayers().get(specified.get("player").getAsInt())
                : card(specified.get("card").getAsString());
            if (!sa.canTarget(chosen)) return false;
            if (chosen instanceof Player) sa.getTargets().add((Player)chosen);
            else sa.getTargets().add((Card)chosen);
            return true;
        }
        @Override public List<SpellAbility> chooseSpellAbilityToPlay() {
            if (explicitPriority()) return explicitChoice();
            // Native empty combat can skip declareAttackers entirely. Probe its
            // eligibility API before advancing the explicit empty declaration.
            if (game.getStack().isEmpty() && game.getPhaseHandler().getPlayerTurn()==player &&
                game.getPhaseHandler().is(PhaseType.MAIN2) && kind().equals("Attack") && next().has("expect")) {
                Map<String,Object> before=rawState();
                Card attacker=card(next().get("card").getAsString());
                if (CombatUtil.canAttack(attacker,game.getPlayers().get(1-seat)) || !before.equals(rawState()))
                    throw new IllegalStateException("Skipped-step attack rejection probe accepted or changed state");
                consume(cursor);
            }
            if (++callbacks>10000) throw new IllegalStateException("Priority callback limit");
            if (cursor<scenario.getAsJsonArray("actions").size() &&
                game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_BLOCKERS) && kind().equals("FinishBlocks")) {
                Player defender=game.getPlayers().get(next().get("player").getAsInt());
                if (!CombatUtil.canBlock(defender,game.getCombat())) consume(cursor);
            }

            if (game.getStack().isEmpty() && game.getPhaseHandler().is(PhaseType.COMBAT_DECLARE_ATTACKERS) &&
                game.getCombat()!=null && !game.getCombat().getAttackers().isEmpty()) checkpoints.add(rawState());
            if (game.getStack().isEmpty() && game.getPhaseHandler().getPlayerTurn()==player &&
                (game.getPhaseHandler().is(PhaseType.MAIN1) || game.getPhaseHandler().is(PhaseType.MAIN2))) {
                if (game.getPhaseHandler().is(PhaseType.MAIN2) && kind().equals("FinishAttacks") &&
                    (game.getCombat()==null || game.getCombat().getAttackers().isEmpty())) consume(cursor);
                if (game.getPhaseHandler().is(PhaseType.MAIN2) && kind().equals("FinishBlocks")) {
                    if (game.getCombat()!=null && !game.getCombat().getAllBlockers().isEmpty())
                        throw new IllegalStateException("Unrelayed blockers");
                    consume(cursor);
                }
                checkpoints.add(rawState());
                if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong deciding player");
                if (kind().equals("Pass")) { consume(cursor); return null; }
                Card c=card(next().get("card").getAsString());
                if (next().has("expect")) {
                    Map<String,Object> before=rawState();
                    SpellAbility rejected = kind().equals("PlayLand") ? new LandAbility(c,c.getCurrentState())
                        : c.getSpellAbilities().get(0);
                    rejected.setActivatingPlayer(player);
                    boolean accepted=rejected.canPlay() && PlaySpellAbility.playSpellAbility(this,player,rejected);
                    if (accepted || !before.equals(rawState())) throw new IllegalStateException("Rejection probe accepted or changed state");
                    consume(cursor); return chooseSpellAbilityToPlay();
                }
                if (kind().equals("PlayLand")) {
                    SpellAbility sa=new LandAbility(c,c.getCurrentState()); sa.setActivatingPlayer(player);
                    return List.of(sa);
                }
                if (!kind().equals("Cast")) throw new UnsupportedOperationException("Unexpected action " + kind());
                for (SpellAbility sa:c.getSpellAbilities()) {
                    sa.setActivatingPlayer(player); if (sa.isSpell() && sa.canPlay()) return List.of(sa);
                }
                throw new IllegalStateException("No playable spell for " + stable(c));
            }
            return null;
        }
        @Override public boolean playChosenSpellAbility(SpellAbility sa) {
            if (!PlaySpellAbility.playSpellAbility(this,player,sa)) throw new IllegalStateException("Forge rejected play");
            consume(cursor); return true;
        }
        @Override public SpellAbility getAbilityToPlay(Card c,List<SpellAbility> abilities,ITriggerEvent event) {
            if (abilities.size()!=1) throw new UnsupportedOperationException("Ambiguous spell mode"); return abilities.get(0);
        }
        @Override public CostDecisionMakerBase getCostDecisionMaker(Player p,SpellAbility sa,boolean effect,String prompt) {
            return new RejectingCosts(p,sa) {
                @Override public PaymentDecision visit(CostTap cost) { return PaymentDecision.number(1); }
                @Override public PaymentDecision visit(CostPartMana cost) { return PaymentDecision.number(0); }
            };
        }
        @Override public boolean payManaCost(ManaCost cost,CostPartMana part,SpellAbility sa,String prompt,ManaConversionMatrix matrix,boolean effect) {
            if (explicitPriority()) {
                ManaCostBeingPaid remaining=new ManaCostBeingPaid(cost);
                if (cost.isZero()) return true; // Basic-land mana abilities have no mana cost.
                JsonArray payment=next().getAsJsonArray("payment");
                List<Mana> selected=new ArrayList<>();
                for (int color=0;color<MANA_COLORS.length;color++) {
                    int count=payment.get(color).getAsInt();
                    for (Mana mana:player.getManaPool())
                        if (count>0 && mana.getColor()==MANA_COLORS[color]) { selected.add(mana); count--; }
                    if (count!=0) return false;
                }
                // The native payer decides which cost shard each explicitly selected unit pays.
                for (Mana mana:selected)
                    if (!player.getManaPool().tryPayCostWithMana(sa,remaining,mana,false)) return false;
                return remaining.isPaid();
            }
            if (!cost.isZero()) {
                for (JsonElement id:next().getAsJsonArray("payment")) {
                    Card land=card(id.getAsString());
                    if (land.isTapped() || land.getManaAbilities().size()!=1) throw new IllegalStateException("Invalid payment land: " + land + " tapped=" + land.isTapped() + " abilities=" + land.getManaAbilities());
                    SpellAbility mana=land.getManaAbilities().get(0); mana.setActivatingPlayer(player);
                    if (!PlaySpellAbility.playSpellAbility(this,player,mana)) throw new IllegalStateException("Mana activation rejected");
                }
            }
            ManaCostBeingPaid remaining=new ManaCostBeingPaid(cost);
            if (!player.getManaPool().payManaCostFromPool(remaining,sa,false,new ArrayList<>())) {
                if (next().has("expect")) return false;
                throw new IllegalStateException("Mana payment rejected");
            }
            return remaining.isPaid();
        }
        @Override public void declareAttackers(Player p,Combat combat) {
            damagePrefixes.clear(); sampledDamage.clear(); stepAllocations.clear();
            while (kind().equals("Attack")) {
                if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong attacking player");
                Card c=card(next().get("card").getAsString());
                Player defender=game.getPlayers().get(1-seat);
                if (next().has("expect")) {
                    Map<String,Object> before=rawState();
                    if (CombatUtil.canAttack(c,defender) || !before.equals(rawState()))
                        throw new IllegalStateException("Attack rejection probe accepted or changed state");
                    consume(cursor); continue;
                }
                if (!CombatUtil.canAttack(c,defender)) throw new IllegalStateException("Illegal attacker");
                combat.addAttacker(c,defender); consume(cursor);
            }
            if (!kind().equals("FinishAttacks")) throw new IllegalStateException("Missing FinishAttacks"); consume(cursor);
        }
        @Override public void declareBlockers(Player p,Combat combat) {
            while (kind().equals("Block")) {
                if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong blocking player");
                Card blocker=card(next().get("blocker").getAsString()), attacker=card(next().get("attacker").getAsString());
                if (next().has("expect")) {
                    Map<String,Object> before=rawState();
                    if (CombatUtil.canBlock(attacker,blocker,combat) || !before.equals(rawState()))
                        throw new IllegalStateException("Block rejection probe accepted or changed state");
                    consume(cursor); continue;
                }
                if (!CombatUtil.canBlock(attacker,blocker,combat)) throw new IllegalStateException("Illegal blocker");
                combat.addBlocker(attacker,blocker); consume(cursor);
            }
            if (!kind().equals("FinishBlocks")) throw new IllegalStateException("Missing FinishBlocks"); consume(cursor);
            if (!explicitPriority()) collectAllocations(1-seat);
        }

        @Override public Map<Card,Integer> assignCombatDamage(Card attacker,CardCollectionView blockers,CardCollectionView remaining,int damage,GameEntity defender,boolean override) {
            String step=game.getPhaseHandler().is(PhaseType.COMBAT_FIRST_STRIKE_DAMAGE) ? "early" : "normal";
            if (explicitPriority() && allocationAction()) collectAllocations(seat);
            if (damagePrefixes.containsKey(step) && sampledDamage.add(step)) {
                Map<String,Object> state=rawState(); state.put("action_prefix_length",damagePrefixes.get(step));
                state.put("before_damage",true); state.put("actor",seat); state.put("first_damage_step",step.equals("early")); checkpoints.add(state);
            }
            Map<Card,Integer> result=new LinkedHashMap<>();
            if (blockers.isEmpty()) { result.put(null,damage); return result; }
            Map<String,Integer> choice=stepAllocations.getOrDefault(step,Collections.emptyMap()).get(stable(attacker));
            if (choice==null && blockers.size()==1) { result.put(blockers.get(0),damage); return result; }
            if (choice==null) throw new IllegalStateException("Missing damage allocation");
            for (Card blocker:blockers) result.put(blocker,choice.getOrDefault(stable(blocker),0));
            int face=choice.getOrDefault("player",0);
            if (face>0) {
                if (!attacker.hasKeyword(forge.game.keyword.Keyword.TRAMPLE)) throw new IllegalStateException("Native source lacks trample");
                for (Card blocker:blockers) {
                    int lethal=blocker.getExcessDamageValue(attacker.hasKeyword(forge.game.keyword.Keyword.DEATHTOUCH));
                    if (result.get(blocker)<lethal) throw new IllegalStateException("Native lethal allocation not met");
                }
            }
            result.put(null,face);
            if (result.values().stream().mapToInt(Integer::intValue).sum()!=damage)
                throw new IllegalStateException("Allocation does not exhaust native combat damage");
            return result;
        }
        @Override public CardCollectionView chooseCardsToDiscardToMaximumHandSize(int count) {
            CardCollection result=new CardCollection();
            for (int i=0;i<count;i++) {
                if (!kind().equals("Discard")) throw new IllegalStateException("Missing discard");
                result.add(card(next().get("card").getAsString())); consume(cursor);
            }
            return result;
        }
        @Override public void reveal(CardCollectionView c,ZoneType z,Player p,String m,boolean suffix) { }
        @Override public void autoPassCancel() { }
        @Override public void awaitNextInput() { }
        @Override public CardCollectionView orderMoveToZoneList(CardCollectionView cards,ZoneType zone,SpellAbility sa) { return cards; }
        @Override public List<SpellAbility> chooseSaToActivateFromOpeningHand(List<SpellAbility> abilities) {
            if (!abilities.isEmpty()) throw new UnsupportedOperationException("Opening abilities"); return List.of();
        }
    }
    public static void main(String[] args) throws Exception {
        PrintStream protocol=System.out; System.setOut(System.err);
        scenario=JsonParser.parseString(Files.readString(Path.of(args[0]))).getAsJsonObject();
        if (scenario.get("version").getAsInt()!=1 && !explicitPriority()) throw new IllegalArgumentException("Protocol version");
        for (int p=0;p<2;p++) {
            Deque<JsonArray> queue=new ArrayDeque<>();
            for (JsonElement element:scenario.getAsJsonArray("actions")) {
                JsonObject a=element.getAsJsonObject();
                if (a.has("shuffles") && a.getAsJsonObject("shuffles").has(Integer.toString(p)))
                    queue.add(a.getAsJsonObject("shuffles").getAsJsonArray(Integer.toString(p)));
            }
            permutations.put(p,queue);
        }
        Path resources=Path.of(args[1]);
        Localizer.getInstance().initialize("en-US",resources.resolve("languages").toString());
        Lang.createInstance("en-US");
        Map<String,List<String>> types=FileSection.parseSections(Files.readAllLines(resources.resolve("lists/TypeLists.txt")));
        types.forEach(CardType.Helper::parseTypes);
        CardType.Constant.LOADED.set();
        Path text=Path.of(args[2]); Files.createDirectories(text);
        if (sharedEffects()) {
            // Native token definitions and edition metadata are pinned text data.
            new StaticData(new CardStorageReader(text.toString(),null,false),
                new CardStorageReader(resources.resolve("tokenscripts").toString(),null,false),null,null,
                resources.resolve("editions").toString(),text.toString(),text.toString(),text.toString(),
                "LATEST_ART_ALL_EDITIONS",false,false,false);
        } else {
            new StaticData(new CardStorageReader(text.toString(),null,false),null,text.toString(),text.toString(),text.toString(),"LATEST_ART_ALL_EDITIONS",false);
        }
        StaticData.instance().setMulliganRule(MulliganDefs.MulliganRule.London);
        List<RegisteredPlayer> registrations=new ArrayList<>();
        for (int p=0;p<2;p++) registrations.add(new RegisteredPlayer(new Deck()).setPlayer(new Lobby(p)));
        GameRules rules=new GameRules(GameType.Constructed);
        rules.setOrderCombatants(false); // CR 510.1c after the November 2024 revision
        game=new Game(registrations,rules,new Match(rules,registrations,"controlled"));
        for (int p=0;p<2;p++) {
            Player player=game.getPlayers().get(p);
            for (JsonElement element:scenario.getAsJsonArray("libraries").get(p).getAsJsonArray()) {
                String id=element.getAsString(),name=scenario.getAsJsonObject("cards").get(id).getAsString();
                String filename=name.toLowerCase(Locale.ROOT).replace(' ','_')+".txt";
                Path file=resources.resolve("cardsfolder").resolve(filename.substring(0,1)).resolve(filename);
                CardRules cardRules=CardRules.fromScript(Files.readAllLines(file));
                Card c=CardFactory.getCard(new PaperCard(cardRules,"",CardRarity.Common),player,game);
                ids.put(id,c.getId()); copies.put(c.getId(),id);
                player.getZone(ZoneType.Library).add(c);
            }
        }
        try {
            game.getAction().startGame(null);
            if (cursor != scenario.getAsJsonArray("actions").size() || !game.isGameOver())
                throw new IllegalStateException("Reference ended prematurely");
            Map<String,Object> result=new LinkedHashMap<>(); result.put("status","executed");
            int winner=-1; String reason=null;
            for (Player p:game.getRegisteredPlayers()) {
                if (p.hasWon()) winner=p.getId();
                if (p.hasLost()) reason=p.getOutcome().lossState.name();
            }
            result.put("winner",winner); result.put("reason",reason); result.put("action_prefix_length",cursor);
            result.put("raw_checkpoints",checkpoints); result.put("terminal",rawState());
            protocol.println(JSON.toJson(result));
        } catch (RuntimeException error) {
            Map<String,Object> result=new LinkedHashMap<>(); result.put("status","unsupported");
            result.put("error",error.toString()); result.put("action_prefix_length",cursor); result.put("raw_checkpoints",checkpoints);
            protocol.println(JSON.toJson(result)); error.printStackTrace(System.err); System.exit(2);
        }
    }
}
