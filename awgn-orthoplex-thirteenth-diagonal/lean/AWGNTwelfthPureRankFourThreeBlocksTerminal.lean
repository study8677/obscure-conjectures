import AWGNTwelfthPureRankFourSupportRoutes
import AWGNTwelfthRankFourTriplePositiveTerminal
import AWGNTwelfthRankFourOpposedFirstCompact
import AWGNTwelfthRankFourTallPairSecondTerminal
import AWGNTwelfthRankFourRemainingTriangleTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)

private theorem finite_index_three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  by_cases p : i.val=0
  · exact Or.inl (Fin.ext p)
  · by_cases q : i.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by have h:=i.isLt;change i.val=2;omega)))

set_option maxHeartbeats 10000000 in
theorem TenthLowFamilyLabelsSixResidual.pure_rank_four_three_blocks_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=4) (hq : B.q=3) (hb : B.b=0)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=4)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) (dep : B.dependent P)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSixResidual base Z B.F (f+1) := by
  rcases B.pure_rank_four_support_routes ha hb P dep y yl with ⟨i,j,ij,iz,jz,⟨a,b,ap,bp,rel⟩⟩ |
    ⟨i,j,k,ij,ik,jk,iz,jz,kz,⟨a,b,c,ap,bp,cp,rel⟩⟩
  · have ine : i.val≠j.val := fun e=>ij (Fin.ext e)
    let l := 3-i.val-j.val
    have ll : l<B.q := by have a:=i.isLt;have b:=j.isLt;dsimp [l];omega
    let k : Fin B.q := ⟨l,ll⟩
    have ki : k≠i := by
      intro e
      have ep : l=i.val := congrArg Fin.val e
      have a:=i.isLt;have b:=j.isLt;dsimp [l] at ep;omega
    have kj : k≠j := by
      intro e
      have ep : l=j.val := congrArg Fin.val e
      have a:=i.isLt;have b:=j.isLt;dsimp [l] at ep;omega
    let r := b/a
    have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
    have cancel u : (P.cov i).pk.val u+r*(P.cov j).pk.val u=0 := by
      have J := awgn_normalize_quad a b 0 0 ((P.cov i).pk.val u) ((P.cov j).pk.val u) 0 0 ap
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel u)
      simpa only [r,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using J
    obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r rp cancel K0 sp y yl
    have rank := rk i j k ij (Ne.symm ki) (Ne.symm kj)
    rcases H.rank_four_opposed_first_compact ij k ki kj rank sp yl with finished|second
    · exact Or.inl finished
    · by_cases pa : B.k k=1
      · exact Or.inr (H.rank_four_tall_pair_second_terminal (by omega) k ki kj pa second K0 sp yl)
      · have P := B.kpos i
        have Q := B.kpos j
        have R := B.kpos k
        exact Or.inr (H.rank_four_remaining_triangle_terminal (by omega) k ki kj (by omega) second K0 sp yl)
  · let I : Fin 3→Fin B.q := Fin.cases i (Fin.cases j (fun _=>k))
    let w : Fin 3→R := Fin.cases a (Fin.cases b (fun _=>c))
    have Ii : Function.Injective I := by
      intro x y e
      rcases finite_index_three_cases x with rfl|rfl|rfl <;> rcases finite_index_three_cases y with rfl|rfl|rfl
      all_goals first | rfl | exact (ij e).elim | exact (ik e).elim | exact (jk e).elim |
        exact (ij e.symm).elim | exact (ik e.symm).elim | exact (jk e.symm).elim
    have Iz x : (P.cov (I x)).pk.weight=0 := Fin.cases (motive:=fun x=>(P.cov (I x)).pk.weight=0) iz
      (Fin.cases (motive:=fun x=>(P.cov (I x.succ)).pk.weight=0) jz (fun _=>kz)) x
    have wp x : 0<w x := Fin.cases (motive:=fun x=>0<w x) ap (Fin.cases (motive:=fun x=>0<w x.succ) bp (fun _=>cp)) x
    have wz : coordinates (fun x=>(P.cov (I x)).pk.val) w=(fun _=>0) := by
      funext u
      rw [awgn_coordinates_three]
      exact rel u
    exact Or.inr (B.rank_four_triple_positive_terminal P I Ii Iz w wp wz (rk i j k ij ik jk) K0 sp y yl)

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
