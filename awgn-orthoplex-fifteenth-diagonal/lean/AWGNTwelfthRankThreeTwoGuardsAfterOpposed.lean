import AWGNTwelfthRankThreeOpposedPairTerminal
import AWGNTwelfthRankThreeTwoGuardSupportDispatch
import AWGNTwelfthAfterLowOneGuardTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates joinVectors CoordinateIndependent finSum dot)

private theorem another_of_three {q : Nat} (hq : q=3) (i j : Fin q) (ne : i≠j) : ∃ k : Fin q,k≠i ∧ k≠j := by
  have n : i.val≠j.val := fun e=>ne (Fin.ext e)
  let k₀ := 3-i.val-j.val
  have bounds : k₀<q := by have a:=i.isLt;have b:=j.isLt;dsimp [k₀];omega
  let k : Fin q := ⟨k₀,bounds⟩
  refine ⟨k,?_,?_⟩
  · intro e
    have e' : k₀=i.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega
  · intro e
    have e' : k₀=j.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega

set_option maxHeartbeats 2350000 in
theorem TenthLowFamilyLabelsSixResidual.two_macro_pair_circuit_either_has_guard_or_opposes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ei : Function.Injective E) (Ez : ∀ u,(P.cov (E u)).pk.weight=0)
    (I : Fin 2→Fin (B.b+z)) (Ii : Function.Injective I) (c : Fin 2→R) (cp : ∀ u,0<c u) :
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>D (I i)) c=(fun _=>0) → (∃ u d,I u=Fin.castAdd z d) ∨ B.opposed_two_macros P := by
  intro D zero
  classical
  by_cases guard : ∃ u d,I u=Fin.castAdd z d
  · exact Or.inl guard
  have macros (u : Fin 2) : ∃ m,I u=Fin.natAdd B.b m := by
    have aux (a : Fin (B.b+z)) : I u=a→∃ m,I u=Fin.natAdd B.b m := by
      refine Fin.addCases (motive:=fun a=>I u=a→∃ m,I u=Fin.natAdd B.b m) ?_ ?_ a
      · exact fun d h=>(guard ⟨u,d,h⟩).elim
      · exact fun m h=>⟨m,h⟩
    exact aux (I u) rfl
  obtain ⟨i,ei⟩ := macros 0
  obtain ⟨j,ej⟩ := macros 1
  have ne : i≠j := fun eq=>(by decide : (0:Fin 2)≠1) (Ii (ei.trans ((congrArg (Fin.natAdd B.b) eq).trans ej.symm)))
  have Di : D (I 0)=(P.cov (E i)).pk.val := by rw [ei];simp only [D,joinVectors,Fin.addCases_right]
  have Dj : D (I 1)=(P.cov (E j)).pk.val := by rw [ej];simp only [D,joinVectors,Fin.addCases_right]
  let r := c 1/c 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
  refine Or.inr ⟨E i,E j,r,(fun e=>ne (Ei e)),Ez i,Ez j,rp,?_⟩
  intro a
  have u := congrFun zero a
  change finSum (fun i : Fin 2=>c i*D (I i) a)=0 at u
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero] at u
  change c 0*D (I 0) a+c 1*D (I 1) a=0 at u
  rw [Di,Dj] at u
  have x := awgn_normalize_quad (c 0) (c 1) 0 0 ((P.cov (E i)).pk.val a) ((P.cov (E j)).pk.val a)
    0 0 (cp 0) (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using u)
  simpa only [r,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using x

set_option maxHeartbeats 2150000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_dispatch_after_opposed {m n f h : Nat}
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
    (B.rankThreeTwoGuardResidualCircuit P ∧ ¬B.opposed_two_macros P) := by
  classical
  by_cases op : B.opposed_two_macros P
  · obtain ⟨i,j,r,ij,iz,jz,rp,rel⟩ := op
    obtain ⟨k,ki,kj⟩ := another_of_three hq i j ij
    have old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)) := by funext u;have e:=rel u;grind only
    rcases B.rank_three_opposed_pair_closes P i j k ij ki kj (rk i j k ij (Ne.symm ki) (Ne.symm kj))
      hb iz jz r rp old K0 sp y yl with exactEdge|stable
    · exact Or.inl exactEdge
    · exact Or.inr (Or.inr (Or.inl stable))
  · rcases B.rank_three_two_guard_dispatch ha hq hb rk P dep K0 sp y yl with tri|stable|rest
    · exact Or.inr (Or.inl tri)
    · exact Or.inr (Or.inr (Or.inl stable))
    · exact Or.inr (Or.inr (Or.inr ⟨rest,op⟩))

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
