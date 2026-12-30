// SPDX-License-Identifier: MIT
// Harness against pinned XMage public engine APIs; no copied game-rule implementation.
import com.google.gson.*;
import java.io.*;
import java.nio.file.*;
import java.util.*;
import mage.abilities.Ability;
import mage.abilities.TriggeredAbility;
import mage.counters.CounterType;
import mage.abilities.costs.mana.ManaCost;
import mage.cards.Card;
import mage.cards.CardSetInfo;
import mage.cards.decks.Deck;
import mage.constants.*;
import mage.game.*;
import mage.game.mulligan.MulliganType;
import mage.game.permanent.Permanent;
import mage.players.*;

public final class XMageAdapter {
    static final Gson JSON = new GsonBuilder().serializeNulls().create();
    static JsonObject scenario;
    static final Map<String, UUID> ids = new LinkedHashMap<>();
    static final Map<UUID, String> copies = new HashMap<>();
    static final ControlledPlayer[] players = new ControlledPlayer[2];
    static final List<Object> checkpoints = new ArrayList<>();
    static final List<String> engineErrors=new ArrayList<>();
    static int cursor;
    static boolean explicitPriority() { return (scenario.get("version").getAsInt()==2 || scenario.get("version").getAsInt()==3 || sharedEffects()); }
    static boolean sharedEffects() { return scenario.get("version").getAsInt()==4; }
    static TriggeredAbility placingTrigger;
    static int seatOf(UUID id) {
        if (id==null) return 0;
        for (int p=0;p<2;p++) if (players[p].getId().equals(id)) return p;
        throw new IllegalStateException("Unknown native player " + id);
    }
    static List<Integer> manaPool(Player player) {
        mage.players.ManaPool pool=player.getManaPool();
        return List.of(pool.getWhite(),pool.getBlue(),pool.getBlack(),pool.getRed(),pool.getGreen(),pool.getColorless());
    }
    static final BitSet consumed = new BitSet();
    static final Map<Integer,Deque<JsonArray>> permutations = new HashMap<>();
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
    static Map<String,Object> terminal;
    static int callbacks;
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
    static final String[] CLASSES = {"basiclands.Forest", "g.GrizzlyBears", "r.RuneclawBear",
        "c.CentaurCourser", "n.NessianCourser", "r.RumblingBaloth", "v.VastwoodGorger",
        "basiclands.Plains", "s.SavannahLions", "e.EliteVanguard", "s.SilvercoatLion",
        "t.TravelingPhilosopher", "p.PillarfieldOx", "s.SiegeMastodon", "b.BearCub", "s.SerraAngel", "a.AbbeyGriffin", "c.CanopySpider", "g.GiantSpider",
        "basiclands.Mountain", "r.RagingGoblin", "g.GoblinChariot",
        "y.YouthfulKnight", "t.TundraWolves", "f.FencingAce", "r.RidgetopRaptor",
        "s.StampedingRhino", "c.ChargingMonstrosaur", "s.SedgeScorpion", "m.MossViper",
        "d.DaybreakChaplain", "t.TrainedCaracal", "b.Brawn", "g.GreaterBasilisk", "s.Shock", "l.LightningStrike", "a.ArcTrail", "basiclands.Island", "d.Divination", "c.Concentrate",
        "p.Plummet", "v.Vengeance", "g.GiantGrowth", "t.TitanicGrowth", "j.Jump", "m.MightyLeap", "l.LlanowarElves", "e.ElvishMystic",
        "p.ProdigalSorcerer", "p.ProdigalPyromancer", "a.Archivist", "a.AzureMage", "e.ElvishVisionary", "f.FeralProwler", "i.IronshellBeetle", "b.Battlegrowth",
        "d.DawnElemental", "d.DoomedTraveler", "r.RaiseTheAlarm", "d.DragonFodder"};
    static final String[] NAMES = {"Forest", "Grizzly Bears", "Runeclaw Bear", "Centaur Courser",
        "Nessian Courser", "Rumbling Baloth", "Vastwood Gorger", "Plains", "Savannah Lions",
        "Elite Vanguard", "Silvercoat Lion", "Traveling Philosopher", "Pillarfield Ox", "Siege Mastodon", "Bear Cub", "Serra Angel", "Abbey Griffin", "Canopy Spider", "Giant Spider",
        "Mountain", "Raging Goblin", "Goblin Chariot",
        "Youthful Knight", "Tundra Wolves", "Fencing Ace", "Ridgetop Raptor",
        "Stampeding Rhino", "Charging Monstrosaur", "Sedge Scorpion", "Moss Viper",
        "Daybreak Chaplain", "Trained Caracal", "Brawn", "Greater Basilisk", "Shock", "Lightning Strike", "Arc Trail", "Island", "Divination", "Concentrate", "Plummet", "Vengeance",
        "Giant Growth", "Titanic Growth", "Jump", "Mighty Leap", "Llanowar Elves", "Elvish Mystic",
        "Prodigal Sorcerer", "Prodigal Pyromancer", "Archivist", "Azure Mage", "Elvish Visionary", "Feral Prowler", "Ironshell Beetle", "Battlegrowth",
        "Dawn Elemental", "Doomed Traveler", "Raise the Alarm", "Dragon Fodder"};

    static JsonObject next() {
        JsonArray actions = scenario.getAsJsonArray("actions");
        if (cursor >= actions.size()) throw new IllegalStateException("Reference requested action beyond trace");
        return actions.get(cursor).getAsJsonObject();
    }
    static String kind() { return next().get("kind").getAsString(); }
    static String stable(UUID id) {
        String result = copies.get(id);
        if (result == null) throw new IllegalStateException("Unmapped XMage object " + id);
        return result;
    }
    static List<String> pile(Collection<UUID> objects) {
        List<String> result = new ArrayList<>();
        for (UUID id : objects) result.add(stable(id));
        return result;
    }
    static String tokenDefinition(Permanent p) {
        return switch (p.getName()) {
            case "Spirit Token" -> "Spirit";
            case "Soldier Token" -> "Soldier";
            case "Goblin Token" -> "Goblin";
            default -> throw new UnsupportedOperationException("Unknown native token " + p.getName());
        };
    }
    static void discoverTokens(Game game) {
        for (Permanent p : game.getBattlefield().getAllActivePermanents()) {
            if (copies.containsKey(p.getId())) continue;
            if (!p.isToken()) throw new IllegalStateException("Unmapped physical permanent");
            String definition=tokenDefinition(p);
            String label=null;
            for (var entry : scenario.getAsJsonObject("tokens").entrySet()) {
                JsonObject t=entry.getValue().getAsJsonObject();
                if (!ids.containsKey(entry.getKey()) && t.get("created_after").getAsInt()==cursor &&
                    t.get("controller").getAsInt()==seatOf(p.getControllerId()) &&
                    t.get("definition").getAsString().equals(definition)) { label=entry.getKey(); break; }
            }
            if (label==null) throw new IllegalStateException("Unexpected native token at action " + cursor);
            ids.put(label,p.getId()); copies.put(p.getId(),label);
        }
    }
    static String triggerEvent(TriggeredAbility ability) {
        if (ability instanceof mage.abilities.common.EntersBattlefieldTriggeredAbility) return "EntersBattlefield";
        if (ability instanceof mage.abilities.common.DiesSourceTriggeredAbility) return "Dies";
        throw new UnsupportedOperationException("Unhandled native trigger " + ability.getClass().getName());
    }
    static Map<String,Object> pendingTrigger(TriggeredAbility ability) {
        return Map.of("card",stable(ability.getSourceId()),"controller",seatOf(ability.getControllerId()),
            "event",triggerEvent(ability));
    }
    static Map<String,Object> rawState(Game game) {
        if (sharedEffects()) discoverTokens(game);
        Map<String,Object> state = new LinkedHashMap<>();
        state.put("action_prefix_length", cursor);
        state.put("active", game.getActivePlayerId() == null ? 0 : (game.getActivePlayerId().equals(players[0].getId()) ? 0 : 1));
        state.put("turn", game.getTurnNum());
        state.put("step", game.getStep() == null ? null : game.getStep().getType().name());
        List<Object> seats = new ArrayList<>();
        for (ControlledPlayer original : players) {
            Player p = game.getPlayer(original.getId());
            Map<String,Object> seat = new LinkedHashMap<>();
            seat.put("life", p.getLife());
            seat.put("hand", pile(p.getHand()));
            seat.put("library", pile(p.getLibrary().getCardList()));
            seat.put("graveyard", pile(p.getGraveyard()));
            List<Object> board = new ArrayList<>();
            for (Permanent permanent : game.getBattlefield().getAllActivePermanents(p.getId())) {
                Map<String,Object> card = new LinkedHashMap<>();
                card.put("id", stable(permanent.getId()));
                card.put("card", permanent.isToken() && sharedEffects() ? tokenDefinition(permanent) : permanent.getName());
                if (sharedEffects()) {
                    card.put("token",permanent.isToken() ? tokenDefinition(permanent) : null);
                    card.put("counters",permanent.getCounters(game).getCount(CounterType.P1P1));
                }
                card.put("tapped", permanent.isTapped());
                card.put("summoning_sick", !permanent.wasControlledFromStartOfControllerTurn());
                card.put("damage", permanent.getDamage());
                if (scenario.has("observe_effective") && scenario.get("observe_effective").getAsBoolean() && permanent.isCreature(game)) card.put("effective",Map.of(
                    "power",permanent.getPower().getValue(),"toughness",permanent.getToughness().getValue(),
                    "flying",permanent.getAbilities().containsKey(mage.abilities.keyword.FlyingAbility.getInstance().getId())));
                board.add(card);
            }
            seat.put("board", board);
            seats.add(seat);
        }
        state.put("seats", seats);
        List<Object> combat = new ArrayList<>();
        for (mage.game.combat.CombatGroup group:game.getCombat().getGroups()) {
            for (UUID attacker:group.getAttackers()) {
                Map<String,Object> relation=new LinkedHashMap<>();
                relation.put("attacker",stable(attacker)); relation.put("blockers",pile(group.getBlockers()));
                relation.put("blocked",group.getBlocked()); combat.add(relation);
            }
        }
        state.put("combat",combat);
        if (explicitPriority()) {
            int holder=seatOf(game.getState().getPriorityPlayerId());
            state.put("actor",holder);
            state.put("priority",Map.of("active",seatOf(game.getActivePlayerId()),"holder",holder,
                "passed",game.getPlayer(players[1-holder].getId()).isPassed()));
            state.put("mana",Arrays.stream(players).map(p->manaPool(game.getPlayer(p.getId()))).toList());
            List<Object> stack=new ArrayList<>();
            for (mage.game.stack.StackObject item:game.getStack()) {
                List<Object> targets=new ArrayList<>();
                for (mage.target.Target target:item.getStackAbility().getTargets()) for (UUID id:target.getTargets()) {
                    if (game.getPlayer(id)!=null) targets.add(Map.of("player",seatOf(id)));
                    else targets.add(Map.of("card",stable(id)));
                }
                Map<String,Object> entry=new LinkedHashMap<>(Map.of("card",stable(item.getSourceId()),"controller",seatOf(item.getControllerId()),"targets",targets));
                if (!(item instanceof mage.game.stack.Spell)) entry.put("ability",true);
                if (sharedEffects() && item.getStackAbility() instanceof TriggeredAbility) entry.put("trigger",true);
                stack.add(entry);
            }
            Collections.reverse(stack);
            state.put("stack",stack);
            if (sharedEffects()) {
                List<Object> pending=new ArrayList<>();
                for (ControlledPlayer p : players) for (TriggeredAbility a : game.getState().getTriggered(p.getId()))
                    pending.add(pendingTrigger(a));
                if (placingTrigger!=null) pending.add(pendingTrigger(placingTrigger));
                state.put("pending",pending);
                if (!pending.isEmpty()) {
                    // There is a trigger-order choice, not priority, during this callback.
                    int active=seatOf(game.getActivePlayerId());
                    boolean activePending=pending.stream().anyMatch(a -> ((Map<?,?>)a).get("controller").equals(active));
                    state.put("actor",activePending ? active : 1-active);
                }
            }
        }
        return state;
    }

    static class ControlledPlayer extends StubPlayer {
        private final int seat;
        ControlledPlayer(int seat) {
            super("p" + seat, RangeOfInfluence.ONE); this.seat = seat;
            setUserData(mage.players.net.UserData.getDefaultUserDataView());
            // Explicit scenarios relay native mana-pool clicks one unit at a time.
            // Legacy scenarios still activate the prescribed land identities.
            if (explicitPriority()) {
                getUserData().setManaPoolAutomatic(false);
                getManaPool().setAutoPayment(false);
            }
        }
        // XMage snapshots players. Deep-copy the actual serializable engine state;
        // harness schedule/identity maps are static and not game-rule state.
        @Override public Player copy() {
            try {
                ByteArrayOutputStream bytes = new ByteArrayOutputStream();
                try (ObjectOutputStream out = new ObjectOutputStream(bytes)) { out.writeObject(this); }
                try (ObjectInputStream in = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
                    return (Player) in.readObject();
                }
            } catch (IOException | ClassNotFoundException e) { throw new IllegalStateException(e); }
        }
        @Override public void shuffleLibrary(Ability source, Game game) {
            JsonArray permutation = cursor==0 ? scenario.getAsJsonArray("libraries").get(seat).getAsJsonArray()
                : permutations.get(seat).removeFirst();
            Set<UUID> before = new HashSet<>(getLibrary().getCardList());
            Set<UUID> prescribed = new HashSet<>();
            for (JsonElement id:permutation) prescribed.add(ids.get(id.getAsString()));
            if (!before.equals(prescribed) || permutation.size()!=before.size()) throw new IllegalStateException("Invalid shuffle permutation");
            getLibrary().clear();
            for (JsonElement id : permutation)
                getLibrary().putOnBottom(game.getCard(ids.get(id.getAsString())), game);
        }
        @Override public boolean chooseMulligan(Game game) {
            if (next().get("player").getAsInt() != seat || !List.of("Keep","Mulligan").contains(kind()))
                throw new IllegalStateException("Unexpected mulligan declaration or player");
            if (cursor==0) checkpoints.add(rawState(game));
            boolean mulligan=kind().equals("Mulligan");
            consume(cursor);
            return mulligan;
        }
        @Override public boolean chooseTarget(Outcome outcome, mage.target.Target target, Ability source, Game game) {
            if (target instanceof mage.target.common.TargetCardInHand &&
                target.getFilter().getMessage().contains("to put on the bottom of your library")) {
                int index=bottomChoice(seat);
                UUID card=ids.get(scenario.getAsJsonArray("actions").get(index).getAsJsonObject().get("card").getAsString());
                if (!getHand().contains(card) || !target.canTarget(getId(),card,source,game)) throw new IllegalStateException("Illegal bottom choice");
                target.add(card,game); consume(index); return true;
            }
            if (explicitPriority() && (kind().equals("CastTargeted") || kind().equals("Activate") || kind().equals("PlaceTrigger"))) {
                JsonArray targets=next().getAsJsonArray("targets");
                if (targetIndex>=targets.size()) throw new IllegalStateException("Missing target choice");
                JsonObject chosen=targets.get(targetIndex++).getAsJsonObject();
                UUID id=chosen.has("player") ? players[chosen.get("player").getAsInt()].getId()
                    : ids.get(chosen.get("card").getAsString());
                if (!target.canTarget(getId(),id,source,game)) return false;
                target.add(id,game); return true;
            }
            return super.chooseTarget(outcome,target,source,game);
        }
        @Override public TriggeredAbility chooseTriggeredAbility(List<TriggeredAbility> abilities, Game game) {
            if (!sharedEffects()) throw new UnsupportedOperationException("Unexpected trigger ordering");
            return abilities.stream().filter(a -> stable(a.getSourceId()).equals(next().get("card").getAsString()) &&
                triggerEvent(a).equals(next().get("event").getAsString())).findFirst()
                .orElseThrow(() -> new IllegalStateException("Chosen trigger is not pending"));
        }
        @Override public boolean triggerAbility(TriggeredAbility ability, Game game) {
            if (!sharedEffects()) throw new UnsupportedOperationException("Unexpected trigger");
            String action=kind();
            if (!(action.equals("PlaceTrigger") || action.equals("RemoveUnplaceableTrigger")) ||
                next().get("player").getAsInt()!=seat ||
                !stable(ability.getSourceId()).equals(next().get("card").getAsString()) ||
                !triggerEvent(ability).equals(next().get("event").getAsString()))
                throw new IllegalStateException("Native trigger differs from scheduled choice at " + cursor);
            placingTrigger=ability;
            checkpoints.add(rawState(game));
            placingTrigger=null;
            targetIndex=0;
            boolean accepted=super.triggerAbility(ability,game);
            if (accepted!=action.equals("PlaceTrigger")) throw new IllegalStateException("Native trigger placement differs");
            consume(cursor);
            return accepted;
        }
        int targetIndex;
        List<Integer> explicitPoolBefore;
        boolean explicitChoice(Game game) {
            if (++callbacks>100000) throw new IllegalStateException("Priority callback limit");
            // Native engines omit the declaration callback when no attacker is eligible.
            // Execute the declaration-time rejection probe against native eligibility.
            if (game.getStep().getType()==PhaseStep.DECLARE_ATTACKERS &&
                kind().equals("Attack") && next().has("expect") && getAvailableAttackers(game).isEmpty()) {
                Map<String,Object> before=rawState(game);
                Permanent attacker=game.getPermanent(ids.get(next().get("card").getAsString()));
                if (next().get("player").getAsInt()!=seat ||
                    attacker.canAttack(players[1-seat].getId(),game) || !before.equals(rawState(game)))
                    throw new IllegalStateException("Skipped declaration probe accepted or changed state");
                consume(cursor);
            }
            if (game.getStep().getType()==PhaseStep.DECLARE_ATTACKERS && kind().equals("FinishAttacks") &&
                game.getCombat().getGroups().isEmpty() && getAvailableAttackers(game).isEmpty()) consume(cursor);
            checkpoints.add(rawState(game));
            if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong native priority holder at " + game.getStep().getType());
            if (kind().equals("Pass")) { consume(cursor); pass(game); return false; }
            if (kind().equals("Concede")) { concede(game); consume(cursor); return false; }
            Map<String,Object> before=rawState(game);
            boolean accepted;
            targetIndex=0;
            Card card=game.getCard(ids.get(next().get("card").getAsString()));
            List<Integer> pool=manaPool(this);
            switch (kind()) {
                case "PlayLand": accepted=playLand(card,game,false); break;
                case "ActivateMana":
                    Permanent land=game.getPermanent(card.getId());
                    var abilities=land.getAbilities().getActivatedManaAbilities(Zone.BATTLEFIELD);
                    if (abilities.size()!=1) throw new UnsupportedOperationException("Ambiguous mana ability");
                    accepted=activateAbility(abilities.get(0),game); break;
                case "Activate":
                    Permanent source=game.getPermanent(card.getId());
                    var activated=source.getAbilities().getActivatedAbilities(Zone.BATTLEFIELD);
                    if (activated.size()!=1) throw new UnsupportedOperationException("Ambiguous activated ability");
                    explicitPoolBefore=pool;
                    getManaPool().setAutoPayment(false);
                    getManaPool().lockManaType();
                    accepted=activateAbility(activated.get(0),game);
                    if (accepted && !activated.get(0).isManaAbility()) {
                        List<Integer> remaining=manaPool(game.getPlayer(getId()));
                        JsonArray payment=next().getAsJsonArray("payment");
                        for (int color=0;color<6;color++)
                            if (pool.get(color)-remaining.get(color)!=payment.get(color).getAsInt())
                                throw new IllegalStateException("Native activation payment differs from explicit choice");
                    }
                    break;
                case "CastPaid": case "CastTargeted":
                    explicitPoolBefore=pool;
                    getManaPool().setAutoPayment(false);
                    getManaPool().lockManaType();
                    accepted=cast(card.getSpellAbility(),game,false,null);
                    if (accepted) {
                        List<Integer> remaining=manaPool(game.getPlayer(getId()));
                        JsonArray payment=next().getAsJsonArray("payment");
                        for (int color=0;color<6;color++)
                            if (pool.get(color)-remaining.get(color)!=payment.get(color).getAsInt())
                                throw new IllegalStateException("Native payment differs from explicit six-color choice");
                    }
                    break;
                default: throw new UnsupportedOperationException("Unexpected priority action " + kind());
            }
            if (next().has("expect")) {
                if (accepted || !before.equals(rawState(game))) throw new IllegalStateException("Rejected choice changed native state");
            } else if (!accepted) throw new IllegalStateException("Native action rejected: " + kind());
            consume(cursor); return true;
        }
        @Override public boolean priority(Game game) {
            if (explicitPriority()) return explicitChoice(game);
            // XMage skips the attacker-selection callback when no creature can
            // attack. Still execute the scripted native eligibility probe before
            // synchronizing the empty declaration to the postcombat checkpoint.
            if (game.getStack().isEmpty() && game.getActivePlayerId().equals(getId()) &&
                game.getStep().getType() == PhaseStep.POSTCOMBAT_MAIN &&
                kind().equals("Attack") && next().has("expect")) {
                Map<String,Object> before=rawState(game);
                Permanent attacker=game.getPermanent(ids.get(next().get("card").getAsString()));
                if (attacker.canAttack(players[1-seat].getId(),game) || !before.equals(rawState(game)))
                    throw new IllegalStateException("Skipped-step attack rejection probe accepted or changed state");
                consume(cursor);
            }
            if (++callbacks > 10000) throw new IllegalStateException("Priority callback limit exceeded");

            if (game.getStack().isEmpty() && game.getStep().getType()==PhaseStep.DECLARE_ATTACKERS &&
                !game.getCombat().getGroups().isEmpty()) checkpoints.add(rawState(game));
            if (game.getStack().isEmpty() && game.getActivePlayerId().equals(getId()) &&
                (game.getStep().getType() == PhaseStep.PRECOMBAT_MAIN ||
                 game.getStep().getType() == PhaseStep.POSTCOMBAT_MAIN)) {
                if (game.getStep().getType() == PhaseStep.POSTCOMBAT_MAIN && kind().equals("FinishAttacks")
                    && game.getCombat().getGroups().isEmpty()) consume(cursor);
                checkpoints.add(rawState(game));
                if (next().get("player").getAsInt() != seat) throw new IllegalStateException("Wrong deciding player");
                if (next().has("expect")) {
                    Map<String,Object> before=rawState(game);
                    Card card=game.getCard(ids.get(next().get("card").getAsString()));
                    boolean accepted=kind().equals("PlayLand") ? playLand(card,game,false)
                        : cast(card.getSpellAbility(),game,false,null);
                    if (accepted || !before.equals(rawState(game))) throw new IllegalStateException("Rejection probe accepted or changed state");
                    consume(cursor); return true;
                }
                if (kind().equals("PlayLand")) {
                    Card card = game.getCard(ids.get(next().get("card").getAsString()));
                    if (!playLand(card, game, false)) throw new IllegalStateException("XMage rejected land");
                    consume(cursor);
                    return true;
                }
                if (kind().equals("Cast")) {
                    Card card = game.getCard(ids.get(next().get("card").getAsString()));
                    if (!cast(card.getSpellAbility(), game, false, null))
                        throw new IllegalStateException("XMage rejected cast");
                    consume(cursor);
                    return true;
                }
                if (!kind().equals("Pass")) throw new UnsupportedOperationException("Unexpected main action " + kind());
                consume(cursor);
            }
            pass(game);
            return false;
        }
        @Override public boolean playMana(Ability ability, ManaCost unpaid, String prompt, Game game) {
            if (explicitPriority()) {
                if (explicitPoolBefore==null) return false;
                JsonArray prescribed=next().getAsJsonArray("payment");
                List<Integer> remaining=manaPool(this);
                ManaType[] types={ManaType.WHITE,ManaType.BLUE,ManaType.BLACK,
                    ManaType.RED,ManaType.GREEN,ManaType.COLORLESS};
                // Satisfy native colored costs first; then relay the prescribed
                // generic allocation. XMage pays and locks each clicked unit.
                for (int pass=0;pass<2;pass++) for (int color=0;color<types.length;color++) {
                    int spent=explicitPoolBefore.get(color)-remaining.get(color);
                    if (remaining.get(color)>0 && spent<prescribed.get(color).getAsInt()
                            && (pass==1 || unpaid.getMana().get(types[color])>0)) {
                        getManaPool().unlockManaType(types[color]);
                        return true;
                    }
                }
                return false; // No unannounced activation or payment is allowed.
            }
            for (JsonElement id : next().getAsJsonArray("payment")) {
                Permanent land = game.getPermanent(ids.get(id.getAsString()));
                if (!land.isTapped()) {
                    for (mage.abilities.mana.ActivatedManaAbilityImpl mana : land.getAbilities().getActivatedManaAbilities(Zone.BATTLEFIELD))
                        if (activateAbility(mana, game)) return true;
                }
            }
            if (next().has("expect")) return false;
            throw new IllegalStateException("Explicit payment exhausted");
        }
        @Override public void selectAttackers(Game game, UUID attackingPlayerId) {
            damagePrefixes.clear(); sampledDamage.clear(); stepAllocations.clear();
            while (kind().equals("Attack")) {
                if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong attacking player");
                if (next().has("expect")) {
                    Map<String,Object> before=rawState(game);
                    Permanent attacker=game.getPermanent(ids.get(next().get("card").getAsString()));
                    if (attacker.canAttack(players[1-seat].getId(),game) || !before.equals(rawState(game)))
                        throw new IllegalStateException("Attack rejection probe accepted or changed state");
                    consume(cursor); continue;
                }
                declareAttacker(ids.get(next().get("card").getAsString()), players[1-seat].getId(), game, false);
                consume(cursor);
            }
            if (!kind().equals("FinishAttacks")) throw new IllegalStateException("Missing FinishAttacks");
            consume(cursor);
        }
        @Override public void selectBlockers(Ability source, Game game, UUID defendingPlayerId) {
            while (kind().equals("Block")) {
                if (next().get("player").getAsInt()!=seat) throw new IllegalStateException("Wrong blocking player");
                if (next().has("expect")) {
                    Map<String,Object> before=rawState(game);
                    Permanent blocker=game.getPermanent(ids.get(next().get("blocker").getAsString()));
                    if (blocker.canBlock(ids.get(next().get("attacker").getAsString()),game) || !before.equals(rawState(game)))
                        throw new IllegalStateException("Block rejection probe accepted or changed state");
                    consume(cursor); continue;
                }
                declareBlocker(getId(), ids.get(next().get("blocker").getAsString()),
                    ids.get(next().get("attacker").getAsString()), game, false);
                consume(cursor);
            }
            if (!kind().equals("FinishBlocks")) throw new IllegalStateException("Missing FinishBlocks");
            consume(cursor);
            if (!explicitPriority()) collectAllocations(1-seat);
        }

        @Override public List<Integer> getMultiAmountWithIndividualConstraints(Outcome outcome,
                List<mage.util.MultiAmountMessage> messages, int min, int max,
                MultiAmountType type, Game game) {
            String step=game.getStep().getType()==PhaseStep.FIRST_COMBAT_DAMAGE ? "early" : "normal";
            List<Integer> choice=null;
            for (mage.game.combat.CombatGroup group:game.getCombat().getGroups()) {
                Permanent attacker=game.getPermanent(group.getAttackers().get(0));
                if (attacker==null || !type.getHeader().contains(attacker.getLogName())) continue;
                if (choice!=null) throw new IllegalStateException("Ambiguous combat damage dialog");
                Map<String,Integer> assigned=stepAllocations.getOrDefault(step,Collections.emptyMap()).get(stable(attacker.getId()));
                if (assigned==null) throw new IllegalStateException("Missing damage allocation");
                choice=new ArrayList<>();
                for (UUID blocker:group.getBlockers()) {
                    int amount=assigned.getOrDefault(stable(blocker),0);
                    if (assigned.getOrDefault("player",0)>0 && amount<game.getPermanent(blocker).getLethalDamage(attacker.getId(),game))
                        throw new IllegalStateException("Native lethal allocation not met");
                    choice.add(amount);
                }
                if (assigned.getOrDefault("player",0)>0 && !attacker.getAbilities().containsKey(mage.abilities.keyword.TrampleAbility.getInstance().getId()))
                    throw new IllegalStateException("Native source lacks trample");
                if (choice.stream().mapToInt(Integer::intValue).sum()+assigned.getOrDefault("player",0)!=max)
                    throw new IllegalStateException("Allocation does not exhaust native combat damage");
            }
            if (choice==null || choice.size()!=messages.size() || !MultiAmountType.isGoodValues(choice,messages,min,max))
                throw new IllegalStateException("Damage choices differ from native constraints");
            return choice;
        }
        @Override public void discardToMax(Game game) {
            while (cursor < scenario.getAsJsonArray("actions").size() && kind().equals("Discard")) {
                Card card = game.getCard(ids.get(next().get("card").getAsString()));
                if (!discard(card, false, null, game)) throw new IllegalStateException("Discard rejected");
                consume(cursor);
            }
            super.discardToMax(game);
        }
    }

    public static void main(String[] args) throws Exception {
        PrintStream protocol = System.out;
        System.setOut(System.err); // Upstream informational output cannot corrupt the protocol.
        org.apache.log4j.BasicConfigurator.configure();
        org.apache.log4j.Logger.getRootLogger().setLevel(org.apache.log4j.Level.WARN);
        org.apache.log4j.Logger.getRootLogger().addAppender(new org.apache.log4j.AppenderSkeleton() {
            @Override protected void append(org.apache.log4j.spi.LoggingEvent event) {
                if (event.getLevel().isGreaterOrEqual(org.apache.log4j.Level.ERROR)) engineErrors.add(event.getRenderedMessage());
            }
            @Override public void close() { }
            @Override public boolean requiresLayout() { return false; }
        });
        scenario = JsonParser.parseString(Files.readString(Path.of(args[0]))).getAsJsonObject();
        if (scenario.get("version").getAsInt() != 1 && !explicitPriority()) throw new IllegalArgumentException("Protocol version");
        for (int p=0;p<2;p++) {
            Deque<JsonArray> queue=new ArrayDeque<>();
            for (JsonElement element:scenario.getAsJsonArray("actions")) {
                JsonObject a=element.getAsJsonObject();
                if (a.has("shuffles") && a.getAsJsonObject("shuffles").has(Integer.toString(p)))
                    queue.add(a.getAsJsonObject("shuffles").getAsJsonArray(Integer.toString(p)));
            }
            permutations.put(p,queue);
        }
        Game game = new TwoPlayerDuel(MultiplayerAttackOption.LEFT, RangeOfInfluence.ONE,
            MulliganType.LONDON.getMulligan(0), 40, 20, 7) {
                @Override public void fireEvent(mage.game.events.GameEvent event) {
                    super.fireEvent(event);
                    if (event.getType()==mage.game.events.GameEvent.EventType.COMBAT_DAMAGE_STEP_PRE) {
                        String step=getStep().getType()==PhaseStep.FIRST_COMBAT_DAMAGE ? "early" : "normal";
                        if (explicitPriority() && allocationAction()) collectAllocations(seatOf(getActivePlayerId()));
                        if (damagePrefixes.containsKey(step) && sampledDamage.add(step)) {
                            Map<String,Object> state=rawState(this); state.put("action_prefix_length",damagePrefixes.get(step));
                            state.put("before_damage",true); state.put("actor",seatOf(getActivePlayerId())); state.put("first_damage_step",step.equals("early")); checkpoints.add(state);
                        }
                    }
                }
                @Override protected void leave(UUID playerId) {
                    if (terminal == null) terminal = rawState(this);
                    super.leave(playerId);
                }
            };
        game.setGameOptions(new GameOptions());
        for (int p = 0; p < 2; p++) {
            players[p] = new ControlledPlayer(p);
            Deck deck = new Deck();
            for (JsonElement element : scenario.getAsJsonArray("libraries").get(p).getAsJsonArray()) {
                String id = element.getAsString();
                String name = scenario.getAsJsonObject("cards").get(id).getAsString();
                int index = Arrays.asList(NAMES).indexOf(name);
                if (index < 0) throw new IllegalArgumentException("Unsupported card " + name);
                Card card = (Card) Class.forName("mage.cards." + CLASSES[index])
                    .getConstructor(UUID.class, CardSetInfo.class).newInstance(players[p].getId(),
                        new CardSetInfo(name, "TEST", "1", Rarity.COMMON));
                ids.put(id, card.getId()); copies.put(card.getId(), id); deck.getCards().add(card);
            }
            game.loadCards(deck.getCards(), players[p].getId());
            game.addPlayer(players[p], deck);
        }
        try {
            game.start(players[scenario.get("initial_player").getAsInt()].getId());
            if (!engineErrors.isEmpty()) throw new IllegalStateException("XMage reported engine errors: " + engineErrors);
            Map<String,Object> diagnostic = new LinkedHashMap<>();
            if (cursor != scenario.getAsJsonArray("actions").size() || terminal == null ||
                !game.getPlayer(players[0].getId()).hasWon() && !game.getPlayer(players[1].getId()).hasWon())
                throw new IllegalStateException("Reference ended prematurely");
            diagnostic.put("status", "executed");
            diagnostic.put("action_prefix_length", cursor);
            diagnostic.put("raw_checkpoints", checkpoints);
            diagnostic.put("terminal", terminal);
            int winner = game.getPlayer(players[0].getId()).hasWon() ? 0 : 1;
            diagnostic.put("winner", winner);
            if (game.getPlayer(players[1-winner].getId()).getLife() <= 0) diagnostic.put("reason", "Life");
            else if (game.getPlayer(players[1-winner].getId()).getLibrary().isEmptyDraw()) diagnostic.put("reason", "EmptyLibrary");
            else throw new UnsupportedOperationException("Loss reason mapping missing");
            protocol.println(JSON.toJson(diagnostic));
        } catch (RuntimeException error) {
            Map<String,Object> result = new LinkedHashMap<>();
            result.put("status", "unsupported"); result.put("error", error.toString());
            result.put("action_prefix_length", cursor); result.put("raw_checkpoints", checkpoints);
            protocol.println(JSON.toJson(result));
            error.printStackTrace(System.err);
            System.exit(2);
        }
    }
}
