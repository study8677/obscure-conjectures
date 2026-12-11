import AWGNTwelfthRankThreeOneGuardTripleDispatch
import AWGNTwelfthRankThreeMixedPairCircuit
import AWGNTwelfthRankThreeFirstMixedGuardDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent)

set_option maxHeartbeats 5000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_dispatch_after_triple {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=3) (hq : B.q=3) (hb : B.b=2)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨
    ∃ i : Fin B.q,∃ d : Fin B.b,∃ r:R,0<r ∧ (P.cov i).pk.weight=0 ∧
      ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0 := by
  rcases B.rank_three_two_guard_dispatch_after_opposed ha hq hb rk P dep K0 sp y yl with two|tri|stable|⟨rest,no⟩
  · exact Or.inl two
  · exact Or.inr (Or.inl tri)
  · exact Or.inr (Or.inr (Or.inl stable))
  obtain ⟨z,E,Ei,Ez,a,I,c,lo,hi,Ii,cp,cz,bas,_unused,⟨j,p,jp⟩,one⟩ := rest
  have cases : a=1 ∨ a=2 := by omega
  rcases cases with rfl|rfl
  · rcases B.two_macro_pair_circuit_either_has_guard_or_opposes P E Ei Ez I Ii c cp cz with ⟨g,d,gd⟩|bad
    · have ne : g≠j := by
        intro eq
        subst g
        have ee : Fin.castAdd z d=Fin.natAdd B.b p := gd.symm.trans jp
        have ev := congrArg Fin.val ee
        have hd := d.isLt
        change d.val=B.b+p.val at ev
        omega
      obtain ⟨r,rp,wz,opp⟩ := B.two_row_guard_macro_circuit_is_opposition P E Ez I c cp g j ne d p gd jp cz
      exact Or.inr (Or.inr (Or.inr ⟨E p,d,r,rp,wz,opp⟩))
    · exact (no bad).elim
  · obtain ⟨d,⟨l,ld⟩,other⟩ := one rfl
    exact Or.inr (Or.inr (Or.inl
      (B.rank_three_residual_single_guard_triple hq hb P E Ei Ez I Ii c cp d l ld other K0 sp y yl cz bas)))

set_option maxHeartbeats 5000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_only_mixed_second_stage {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=3) (hq : B.q=3) (hb : B.b=2)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨
    ∃ (i : Fin B.q) (d e : Fin B.b) (I : Fin 2→Fin B.q)
      (H : LowOneGuardInitialActivationSixResidual B i (I 0) d P y)
      (R0 : FirstMixedGuardFamilyPacket H I),
      e≠d ∧ AwgnFieldProjection.dot (v (B.D d)) (v (B.D e))=0 ∧ Function.Injective I ∧ (∀ k,I k≠i) ∧
      B.k i+(B.k (I 0)+B.k (I 1))=3 ∧ R0.remainingGuardCircuit e := by
  rcases B.rank_three_two_guard_dispatch_after_triple ha hq hb rk P dep K0 sp y yl with
    two|three|stable|⟨i,d,r,rp,iz,opp⟩
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr (Or.inl stable))
  have op : PositivePairCancellation (P.cov i).pk.val (v (B.D d)) := by
    refine ⟨1,r,by grind only,rp,fun a=>?_⟩
    simpa only [Lean.Grind.Semiring.one_mul] using opp a
  rcases B.rank_three_initial_mixed_guard_dispatch hq hb d rk P i iz op K0 sp y yl with
    done|⟨e,I,H,R0,ed,de,ii,ni,rkk,rest⟩
  · exact Or.inr (Or.inl done)
  · exact Or.inr (Or.inr (Or.inr ⟨i,d,e,I,H,R0,ed,de,ii,ni,rkk,rest⟩))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
