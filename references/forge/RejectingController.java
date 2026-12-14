// SPDX-License-Identifier: GPL-3.0-or-later
// API signatures derived from pinned Forge PlayerController.java; see README.md.
import com.google.common.collect.ListMultimap;
import com.google.common.collect.Lists;
import com.google.common.collect.Maps;
import com.google.common.collect.Multimap;
import forge.LobbyPlayer;
import forge.card.ColorSet;
import forge.card.ICardFace;
import forge.card.mana.ManaCost;
import forge.card.mana.ManaCostShard;
import forge.deck.Deck;
import forge.deck.DeckSection;
import forge.game.*;
import forge.game.GameOutcome.AnteResult;
import forge.game.ability.AbilityUtils;
import forge.game.ability.effects.RollDiceEffect;
import forge.game.card.*;
import forge.game.card.sticker.Sticker;
import forge.game.combat.Combat;
import forge.game.cost.*;
import forge.game.keyword.KeywordInterface;
import forge.game.mana.Mana;
import forge.game.mana.ManaConversionMatrix;
import forge.game.mana.ManaCostBeingPaid;
import forge.game.replacement.ReplacementEffect;
import forge.game.spellability.*;
import forge.game.staticability.StaticAbility;
import forge.game.trigger.WrappedAbility;
import forge.game.zone.PlayerZone;
import forge.game.zone.ZoneType;
import forge.item.PaperCard;
import forge.util.ITriggerEvent;
import forge.util.collect.FCollectionView;
import org.apache.commons.lang3.tuple.ImmutablePair;
import org.apache.commons.lang3.tuple.Pair;
import java.util.Arrays;
import java.util.Collection;
import java.util.EnumSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import forge.game.player.*;

abstract class RejectingController extends PlayerController {
    RejectingController(Game g, Player p, LobbyPlayer l) { super(g,p,l); }
    @Override public SpellAbility getAbilityToPlay(Card hostCard, List<SpellAbility> abilities, ITriggerEvent triggerEvent) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void playSpellAbilityNoStack(SpellAbility effectSA, boolean mayChoseNewTargets) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<SpellAbility> orderSimultaneousSa(List<SpellAbility> activePlayerSAs) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void orderAndPlaySimultaneousSa(List<SpellAbility> activePlayerSAs) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean playTrigger(Card host, WrappedAbility wrapperAbility, boolean isMandatory) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean playSaFromPlayEffect(SpellAbility tgtSA) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<PaperCard> sideboard(final Deck deck, GameType gameType, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<PaperCard> chooseCardsYouWonToAddToDeck(List<PaperCard> losses) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Map<Card, Integer> assignCombatDamage(Card attacker, CardCollectionView blockers, CardCollectionView remaining, int damageDealt, GameEntity defender, boolean overrideOrder) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Map<GameEntity, Integer> divideShield(Card effectSource, Map<GameEntity, Integer> affected, int shieldAmount) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Map<Byte, Integer> specifyManaCombo(SpellAbility sa, ColorSet colorSet, int manaAmount, boolean different) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView choosePermanentsToSacrifice(SpellAbility sa, int min, int max, CardCollectionView validTargets, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView choosePermanentsToDestroy(SpellAbility sa, int min, int max, CardCollectionView validTargets, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Integer announceRequirements(SpellAbility ability, int min, int max, String announce) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public TargetChoices chooseNewTargetsFor(SpellAbility ability, Predicate<GameObject> filter, boolean optional) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean chooseTargetsFor(SpellAbility currentAbility) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Pair<SpellAbilityStackInstance, GameObject> chooseTarget(SpellAbility sa, List<Pair<SpellAbilityStackInstance, GameObject>> allTargets) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean helpPayForAssistSpell(ManaCostBeingPaid cost, SpellAbility sa, int max, int requested) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Player choosePlayerToAssistPayment(FCollectionView<Player> optionList, SpellAbility sa, String title, int max) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsForEffect(CardCollectionView sourceList, SpellAbility sa, String title, int min, int max, boolean isOptional, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollection chooseCardsForEffectMultiple(Map<String, CardCollection> validMap, SpellAbility sa, String title, boolean isOptional) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public <T extends GameEntity> T chooseSingleEntityForEffect(FCollectionView<T> optionList, DelayedReveal delayedReveal, SpellAbility sa, String title, boolean isOptional, Player relatedPlayer, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public <T extends GameEntity> List<T> chooseEntitiesForEffect(FCollectionView<T> optionList, int min, int max, DelayedReveal delayedReveal, SpellAbility sa, String title, Player relatedPlayer, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<SpellAbility> chooseSpellAbilitiesForEffect(List<SpellAbility> spells, SpellAbility sa, String title, int num, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public SpellAbility chooseSingleSpellForEffect(List<SpellAbility> spells, SpellAbility sa, String title, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmAction(SpellAbility sa, PlayerActionConfirmMode mode, String message, List<String> options, Card cardToShow, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmBidAction(SpellAbility sa, PlayerActionConfirmMode bidlife, String string, int bid, Player winner) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmReplacementEffect(ReplacementEffect replacementEffect, SpellAbility effectSA, GameEntity affected, String question) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmStaticApplication(Card hostCard, PlayerActionConfirmMode mode, String message, String logic) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmTrigger(WrappedAbility sa) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Card> exertAttackers(List<Card> attackers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Card> enlistAttackers(List<Card> attackers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void declareAttackers(Player attacker, Combat combat) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void declareBlockers(Player defender, Combat combat) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollection orderBlockers(Card attacker, CardCollection blockers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollection orderBlocker(final Card attacker, final Card blocker, final CardCollection oldBlockers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollection orderAttackers(Card blocker, CardCollection attackers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void reveal(CardCollectionView cards, ZoneType zone, Player owner, String messagePrefix, boolean addMsgSuffix) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void reveal(List<CardView> cards, ZoneType zone, PlayerView owner, String messagePrefix, boolean addMsgSuffix) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void notifyOfValue(SpellAbility saSource, GameObject realtedTarget, String value) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ImmutablePair<CardCollection, CardCollection> arrangeForScry(CardCollection topN) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ImmutablePair<CardCollection, CardCollection> arrangeForSurveil(CardCollection topN) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean willPutCardOnTop(Card c) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView orderMoveToZoneList(CardCollectionView cards, ZoneType destinationZone, SpellAbility source) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsToDiscardFrom(Player playerDiscard, SpellAbility sa, CardCollection validCards, int min, int max, DelayedReveal delayedReveal) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsToDiscardUnlessType(int min, CardCollectionView hand, String[] unlessTypes, SpellAbility sa) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsToDiscardToMaximumHandSize(int numDiscard) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsToDelve(int genericAmount, CardCollection grave) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Map<Card, ManaCostShard> chooseCardsForConvokeOrImprovise(SpellAbility sa, ManaCost manaCost, CardCollectionView untappedCards, boolean artifacts, boolean creatures, Integer maxReduction) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Card> chooseCardsForSplice(SpellAbility sa, List<Card> cards) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsToRevealFromHand(int min, int max, CardCollectionView valid) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<SpellAbility> chooseSaToActivateFromOpeningHand(List<SpellAbility> usableFromOpeningHand) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Player chooseStartingPlayer(boolean isFirstGame) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public PlayerZone chooseStartingHand(List<PlayerZone> zones) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Mana chooseManaFromPool(List<Mana> manaChoices) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseSomeType(String kindOfType, SpellAbility sa, Collection<String> validTypes, boolean isOptional) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseSector(Card assignee, String ai, List<String> sectors) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Sticker chooseSticker(List<Sticker> options, Card target, SpellAbility sa,
            boolean isOptional) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseStickerNamePosition(Sticker sticker, Card target) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Card chooseCardToKeepStickers(CardCollectionView options) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Card> chooseContraptionsToCrank(List<Card> contraptions) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseSprocket(Card assignee, List<Integer> sprockets) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public PlanarDice choosePDRollToIgnore(List<PlanarDice> rolls) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Integer chooseRollToIgnore(List<Integer> rolls) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Integer> chooseDiceToReroll(List<Integer> rolls) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Integer chooseRollToModify(List<Integer> rolls) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public RollDiceEffect.DieRollResult chooseRollToSwap(List<RollDiceEffect.DieRollResult> rolls) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseRollSwapValue(List<String> swapChoices, Integer currentResult, int power, int toughness) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Object vote(SpellAbility sa, String prompt, List<Object> options, ListMultimap<Object, Player> votes, Player forPlayer, boolean optional) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean mulliganKeepHand(Player player, int cardsToReturn) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView tuckCardsViaMulligan(CardCollectionView hand, int cardsToReturn) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<SpellAbility> chooseSpellAbilityToPlay() { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean playChosenSpellAbility(SpellAbility sa) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<AbilitySub> chooseModeForAbility(SpellAbility sa, List<AbilitySub> possible, int min, int num, boolean allowRepeat) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseNumberForCostReduction(final SpellAbility sa, final int min, final int max) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseNumberForKeywordCost(SpellAbility sa, Cost cost, KeywordInterface keyword, String prompt, int max) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseNumber(SpellAbility sa, String title, int min, int max) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public int chooseNumber(SpellAbility sa, String title, List<Integer> values, Player relatedPlayer) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean chooseBinary(SpellAbility sa, String question, BinaryChoiceType kindOfChoice, Boolean defaultChoice) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean chooseFlipResult(SpellAbility sa, Player flipper, boolean call) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public byte chooseColor(String message, SpellAbility sa, ColorSet colors) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public byte chooseColorAllowColorless(String message, Card c, ColorSet colors) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ColorSet chooseColors(String message, SpellAbility sa, int min, int max, ColorSet options) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ICardFace chooseSingleCardFace(SpellAbility sa, String message, Predicate<ICardFace> cpp, String name) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ICardFace chooseSingleCardFace(SpellAbility sa, List<ICardFace> faces, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardState chooseSingleCardState(SpellAbility sa, List<CardState> states, String message, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean chooseCardsPile(SpellAbility sa, CardCollectionView pile1, CardCollectionView pile2, String faceUp) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CounterType chooseCounterType(List<CounterType> options, SpellAbility sa, String prompt, Map<String, Object> params) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseKeywordForPump(List<String> options, SpellAbility sa, String prompt, Card tgtCard) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean confirmPayment(CostPart costPart, String string, SpellAbility sa) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public ReplacementEffect chooseSingleReplacementEffect(List<ReplacementEffect> possibleReplacers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public StaticAbility chooseSingleStaticAbility(List<StaticAbility> possibleReplacers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseProtectionType(SpellAbility sa, List<String> choices) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void revealAnte(String message, Multimap<Player, PaperCard> removedAnteCards) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void revealAISkipCards(String message, Map<Player, Map<DeckSection, List<? extends PaperCard>>> deckCards) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void revealUnsupported(Map<Player, List<PaperCard>> unsupported) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<OptionalCostValue> chooseOptionalCosts(SpellAbility choosen, List<OptionalCostValue> optionalCostValues) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<CostPart> orderCosts(List<CostPart> costs) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean payCostToPreventEffect(Cost cost, SpellAbility sa, boolean alreadyPaid, FCollectionView<Player> allPayers) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean payCostDuringRoll(Cost cost, SpellAbility sa) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean payCombatCost(Card card, Cost cost, SpellAbility sa, String prompt) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean payManaCost(ManaCost toPay, CostPartMana costPartMana, SpellAbility sa, String prompt, ManaConversionMatrix matrix, boolean effect) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public boolean applyManaToCost(ManaCostBeingPaid toPay, SpellAbility ability, String prompt, ManaConversionMatrix matrix, boolean effect) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CardCollectionView chooseCardsForCost(CardCollectionView optionList, SpellAbility sa, CostPartWithList cpl, int amount, boolean isOptional, String prompt) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public CostDecisionMakerBase getCostDecisionMaker(Player player, SpellAbility ability, boolean effect, String orString) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseCardName(SpellAbility sa, Predicate<ICardFace> cpp, String valid, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public String chooseCardName(SpellAbility sa, List<ICardFace> faces, String message) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public Card chooseSingleCardForZoneChange(ZoneType destination, List<ZoneType> origin, SpellAbility sa, CardCollection fetchList, DelayedReveal delayedReveal, String selectPrompt, boolean isOptional, Player decider) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public List<Card> chooseCardsForZoneChange(ZoneType destination, List<ZoneType> origin, SpellAbility sa, CardCollection fetchList, int min, int max, DelayedReveal delayedReveal, String selectPrompt, Player decider) { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void autoPassCancel() { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void awaitNextInput() { throw new UnsupportedOperationException("Unmapped Forge choice"); }
    @Override public void cancelAwaitNextInput() { throw new UnsupportedOperationException("Unmapped Forge choice"); }
}
