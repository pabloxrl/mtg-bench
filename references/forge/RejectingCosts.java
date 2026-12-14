// SPDX-License-Identifier: GPL-3.0-or-later
// API signatures derived from pinned Forge ICostVisitor.java; see README.md.
import forge.game.cost.*;
import forge.game.player.Player;
import forge.game.spellability.SpellAbility;
abstract class RejectingCosts extends CostDecisionMakerBase {
    RejectingCosts(Player p, SpellAbility s) { super(p,false,s,s.getHostCard()); }
    @Override public boolean paysRightAfterDecision() { return false; }
    @Override public PaymentDecision visit(CostBehold cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostBehold"); }
    @Override public PaymentDecision visit(CostBeholdExile cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostBeholdExile"); }
    @Override public PaymentDecision visit(CostGainControl cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostGainControl"); }
    @Override public PaymentDecision visit(CostChooseColor cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostChooseColor"); }
    @Override public PaymentDecision visit(CostChooseCreatureType cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostChooseCreatureType"); }
    @Override public PaymentDecision visit(CostCollectEvidence cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostCollectEvidence"); }
    @Override public PaymentDecision visit(CostDiscard cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostDiscard"); }
    @Override public PaymentDecision visit(CostDamage cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostDamage"); }
    @Override public PaymentDecision visit(CostDraw cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostDraw"); }
    @Override public PaymentDecision visit(CostExile cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostExile"); }
    @Override public PaymentDecision visit(CostExileFromStack cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostExileFromStack"); }
    @Override public PaymentDecision visit(CostExiledMoveToGrave cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostExiledMoveToGrave"); }
    @Override public PaymentDecision visit(CostExert cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostExert"); }
    @Override public PaymentDecision visit(CostEnlist cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostEnlist"); }
    @Override public PaymentDecision visit(CostFlipCoin cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostFlipCoin"); }
    @Override public PaymentDecision visit(CostForage cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostForage"); }
    @Override public PaymentDecision visit(CostRollDice cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostRollDice"); }
    @Override public PaymentDecision visit(CostMill cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostMill"); }
    @Override public PaymentDecision visit(CostAddMana cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostAddMana"); }
    @Override public PaymentDecision visit(CostPayLife cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPayLife"); }
    @Override public PaymentDecision visit(CostPayEnergy cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPayEnergy"); }
    @Override public PaymentDecision visit(CostGainLife cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostGainLife"); }
    @Override public PaymentDecision visit(CostPartMana cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPartMana"); }
    @Override public PaymentDecision visit(CostPromiseGift cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPromiseGift"); }
    @Override public PaymentDecision visit(CostPutCardToLib cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPutCardToLib"); }
    @Override public PaymentDecision visit(CostTap cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostTap"); }
    @Override public PaymentDecision visit(CostSacrifice cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostSacrifice"); }
    @Override public PaymentDecision visit(CostReturn cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostReturn"); }
    @Override public PaymentDecision visit(CostReveal cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostReveal"); }
    @Override public PaymentDecision visit(CostRevealChosen cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostRevealChosen"); }
    @Override public PaymentDecision visit(CostRemoveAnyCounter cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostRemoveAnyCounter"); }
    @Override public PaymentDecision visit(CostRemoveCounter cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostRemoveCounter"); }
    @Override public PaymentDecision visit(CostPutCounter cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPutCounter"); }
    @Override public PaymentDecision visit(CostPutCounterYou cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPutCounterYou"); }
    @Override public PaymentDecision visit(CostUntapType cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostUntapType"); }
    @Override public PaymentDecision visit(CostUntap cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostUntap"); }
    @Override public PaymentDecision visit(CostUnattach cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostUnattach"); }
    @Override public PaymentDecision visit(CostTapType cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostTapType"); }
    @Override public PaymentDecision visit(CostPayShards cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostPayShards"); }
    @Override public PaymentDecision visit(CostBlight cost) { throw new UnsupportedOperationException("Unmapped Forge cost: CostBlight"); }
}
