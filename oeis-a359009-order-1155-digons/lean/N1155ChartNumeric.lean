import N1155HighRootTable
namespace N1155
open IntCap A359AllOrder
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def scaleH2 : Int := seedScale*seedScale
def capA : V := (highTable 0).add (highTable 22)
def capB : V := (highTable 214).add (highTable 1153)
def capW : V := capB.sub capA
def capD : I := capW.normSq
def capRSmall : I := ((highTable 0).sub (highTable 22)).normSq
def capRLarge : I := ((highTable 214).sub (highTable 1153)).normSq
def capE : I := (capD.add capRSmall).sub capRLarge
def capM2 : I := capD.mul capRSmall
def mU : Int := 11829100987087927520213438433
def projU : Int := (-11829100986862141914874181946)
def yU : Int := 73086807659978617769144
def projected : V := ⟨⟨-mU,projU⟩,⟨-yU,yU⟩⟩
def chartNum : V := capW.cmul projected
def offset : V := ⟨⟨(7224688552294079450622317104),(7224806344043539203582948298)⟩,⟨(-9532331744598141698231753877),(-9532242467348104817340845084)⟩⟩
def precisePhysical : V := capA.add offset

theorem highPositive : 0 < capD.lo ∧ 0 < capRSmall.lo ∧
    capRSmall.hi < capD.lo ∧ capRSmall.hi < capRLarge.lo ∧ capE.hi < 0 := by
  decide +kernel

theorem crossingCheck : 4*capM2.lo > capE.sq.hi := by decide +kernel

theorem chartM : capM2.hi ≤ mU*mU*scaleH2 := by decide +kernel
theorem chartU : capE.hi ≤ 2*projU*seedScale := by decide +kernel
theorem chartY : mU*mU-projU*projU ≤ yU*yU := by decide +kernel
theorem chartMb : capM2.hi*scaleH2 ≤ (mU*mU)*(scaleH2*scaleH2) := by decide +kernel
theorem chartUb : capE.hi*seedScale ≤ (2*projU)*scaleH2 := by decide +kernel

def divisionBounds (n o : I) : Prop :=
    o.lo*capD.lo ≤ seedScale*n.lo ∧ o.lo*capD.hi ≤ seedScale*n.lo ∧
    seedScale*n.hi ≤ o.hi*capD.lo ∧ seedScale*n.hi ≤ o.hi*capD.hi
theorem divisionX : divisionBounds chartNum.x offset.x := by unfold divisionBounds; decide +kernel
theorem divisionY : divisionBounds chartNum.y offset.y := by unfold divisionBounds; decide +kernel

theorem physicalRefinement :
    phaseBoxWithin (rootLiftPower blockScale1155 precisePhysical)
      (rootLiftPower seedScale physicalCap1155) = true := by decide +kernel
end N1155
