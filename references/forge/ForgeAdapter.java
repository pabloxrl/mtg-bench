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
import forge.item.PaperCard;
import forge.util.*;

public final class ForgeAdapter {
    static final Gson JSON = new GsonBuilder().serializeNulls().create();
    static JsonObject scenario;
    static Game game;
    static int cursor, callbacks;
    static final Map<String,Integer> damagePrefixes = new HashMap<>();
    static final Set<String> sampledDamage = new HashSet<>();
    static final Map<String,Map<String,Map<String,Integer>>> stepAllocations = new HashMap<>();
    static boolean allocationAction() { return kind().equals("Assign") || kind().equals("AssignPlayer"); }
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
    static Map<String,Object> rawState() {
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
                permanent.put("id",stable(c)); permanent.put("card",c.getName());
                permanent.put("tapped",c.isTapped()); permanent.put("summoning_sick",c.isFirstTurnControlled());
                permanent.put("damage",c.getDamage()); board.add(permanent);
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
        state.put("combat",relations); return state;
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
        @Override public List<SpellAbility> chooseSpellAbilityToPlay() {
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
            collectAllocations(1-seat);
        }

        @Override public Map<Card,Integer> assignCombatDamage(Card attacker,CardCollectionView blockers,CardCollectionView remaining,int damage,GameEntity defender,boolean override) {
            String step=game.getPhaseHandler().is(PhaseType.COMBAT_FIRST_STRIKE_DAMAGE) ? "early" : "normal";
            if (damagePrefixes.containsKey(step) && sampledDamage.add(step)) {
                Map<String,Object> state=rawState(); state.put("action_prefix_length",damagePrefixes.get(step));
                state.put("before_damage",true); state.put("first_damage_step",step.equals("early")); checkpoints.add(state);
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
        if (scenario.get("version").getAsInt()!=1) throw new IllegalArgumentException("Protocol version");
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
        new StaticData(new CardStorageReader(text.toString(),null,false),null,text.toString(),text.toString(),text.toString(),"LATEST_ART_ALL_EDITIONS",false);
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
