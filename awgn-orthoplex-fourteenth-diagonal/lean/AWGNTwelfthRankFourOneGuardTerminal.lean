import AWGNTwelfthRankFourOneGuardRoutes
import AWGNTwelfthRankFourGuardTripleTerminal
import AWGNTwelfthRankFourInitialOpposedGuardTerminal
import AWGNTwelfthRankFourOpposedGuardLine
import AWGNTwelfthRankFourOpposedGuardRetainedAbsorption
import AWGNTwelfthRankFourOpposedGuardHeadAbsorption

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

private theorem third_index_rank_four {q : Nat} (hq : q=3) (i j : Fin q) (e : i≠j) :
    ∃ k : Fin q,k≠i ∧ k≠j := by
  have ne : i.val≠j.val := fun h=>e (Fin.ext h)
  let L := 3-i.val-j.val
  have ll : L<q := by have a:=i.isLt;have b:=j.isLt;dsimp [L];omega
  let k : Fin q := ⟨L,ll⟩
  refine ⟨k,?_,?_⟩
  · intro e
    have ep : L=i.val := congrArg Fin.val e
    have a:=i.isLt;have b:=j.isLt;dsimp [L] at ep;omega
  · intro e
    have ep : L=j.val := congrArg Fin.val e
    have a:=i.isLt;have b:=j.isLt;dsimp [L] at ep;omega

set_option maxHeartbeats 16000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_four_one_guard_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=4) (hq : B.q=3) (hb : B.b=1)
    (rank : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=4)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  let d : Fin B.b := Fin.cast hb.symm (0:Fin 1)
  let D := v (B.D d)
  let p := fun i=>(P.cov i).pk
  obtain ⟨dp,pD,yD,op⟩ := B.rank_four_one_guard_routes ha hb P dep y yl
  rcases op with ⟨i,j,ij,iz,jz,⟨a,b,ap,bp,eq⟩⟩|⟨i,iz,op⟩|⟨i,j,ij,iz,jz,tri,ind,others,z⟩
  · obtain ⟨k,ki,kj⟩ := third_index_rank_four hq i j ij
    let r := b/a
    have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
    have cancel u : (p i).val u+r*(p j).val u=0 := by
      have H := awgn_normalize_quad a b 0 0 ((p i).val u) ((p j).val u) 0 0 ap
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using eq u)
      simpa only [r,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using H
    have rel : (p i).val=(fun u=> -(r*(p j).val u)) := by funext u;have H:=cancel u;grind only
    have nd : dot (p j).val D=0 := by
      have A : dot D (p i).val≤0 := pD i
      have C : dot D (p j).val≤0 := pD j
      rw [rel,show (fun u=> -(r*(p j).val u))=(fun u=>(-r)*(p j).val u) by funext u;grind only,dot_scale_right_real] at A
      have H := positive_scale_le_cancel rp (show r*(-dot D (p j).val)≤r*0 by grind only)
      rw [dot_comm]
      grind only
    obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r rp cancel K0 sp y yl
    obtain ⟨pkt⟩ := H.rank_four_opposed_guard_first_packet (fun _=>k) d (fun _=>ki) (fun _=>kj) sp
    have rk := rank i j k ij (Ne.symm ki) (Ne.symm kj)
    rcases pkt.guard_line_routes ki kj rk dp nd (pD k) yD sp yl with out|⟨br,yz⟩
    · exact Or.inl out
    · apply Or.inr; apply Or.inr
      rcases br with ⟨c,cp,z,e,pz⟩|⟨c,cp,z,e,pz⟩
      · exact pkt.head_absorbs_guard ki kj rk dp nd sp yl z c cp e pz yz
      · exact pkt.retained_absorbs_guard ki kj rk dp nd K0 sp yl iz jz r rp rel z c cp e pz yz
  · exact Or.inr (B.rank_four_initial_opposed_guard_terminal hq d rank P i iz op K0 sp y yl)
  · obtain ⟨k,ki,kj⟩ := third_index_rank_four hq i j ij
    exact Or.inr (Or.inr (B.rank_four_guard_triple_terminal P i j k ij (Ne.symm ki) (Ne.symm kj)
      (rank i j k ij (Ne.symm ki) (Ne.symm kj)) d iz jz (others k ki kj).1 (others k ki kj).2 tri ind K0 sp y yl z))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
