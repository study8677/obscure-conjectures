import AWGNPairSingletonVirtualFamily

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)

set_option maxHeartbeats 1750000 in
theorem one_pair_singleton_group_cross_domination {b d : Nat}
    (A : Fin 2→Fin d→R) (X : Fin b→Fin d→R) (a : Fin 2→R) (K : R)
    (a0 : ∀ i,0≤a i) (a1 : finSum a=1)
    (cap : ∀ i j,pairSingletonGroup b i≠pairSingletonGroup b j→
      dot (pairSingletonJoin A X i) (pairSingletonJoin A X j)≤K) :
    let g := pairSingletonGroup b
    let U : Fin (b+1)→Fin d→R := Fin.cases (coordinates A a) X
    let β := pairSingletonJoin a (fun _ : Fin b=>1)
    ∀ i j,g i≠g j→0≤K-dot (U (g i)) (U (g j)) ∧
      (β i*β j)*(K-dot (pairSingletonJoin A X i) (pairSingletonJoin A X j))≤K-dot (U (g i)) (U (g j)) := by
  intro g U β i j ne
  let sites : Fin (b+1)→Fin 2→Fin d→R := Fin.cases A (fun (i : Fin b) _=>X i)
  let ref : Fin (b+1)→Fin 2→R := Fin.cases a (fun (_ : Fin b)=>Fin.cases 1 (fun _ : Fin 1=>0))
  let localPos : Fin (b+2)→Fin 2 := pairSingletonJoin id (fun _ : Fin b=>0)
  have recA : ∀ i,sites (g i) (localPos i)=pairSingletonJoin A X i :=
    Fin.cases rfl (fun i=>Fin.cases rfl (fun _=>rfl) i)
  have recR : ∀ i,ref (g i) (localPos i)=β i :=
    Fin.cases rfl (fun i=>Fin.cases rfl (fun _=>rfl) i)
  have allCap : ∀ g₁ g₂,g₁≠g₂→∀ u v,dot (sites g₁ u) (sites g₂ v)≤K := by
    intro i
    refine Fin.cases (fun j=>?_) (fun i j=>?_) i
    · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j ne u v=>?_) j
      refine Fin.cases ?_ (fun i=>?_) u
      · exact cap 0 j.succ.succ ne
      · have H : i.succ=(1:Fin 2) := Fin.ext (by have G:=i.isLt;change i.val+1=1;omega)
        rw [H]
        exact cap (0:Fin (b+1)).succ j.succ.succ ne
    · refine Fin.cases (fun ne u v=>?_) (fun j ne u v=>?_) j
      · refine Fin.cases ?_ (fun j=>?_) v
        · exact cap i.succ.succ 0 ne
        · have H : j.succ=(1:Fin 2) := Fin.ext (by have G:=j.isLt;change j.val+1=1;omega)
          rw [H]
          exact cap i.succ.succ (0:Fin (b+1)).succ ne
      · exact cap i.succ.succ j.succ.succ ne
  have wgt : ∀ i,(∀ j,0≤ref i j) ∧ finSum (ref i)=1 := by
    intro i
    refine Fin.cases ⟨a0,a1⟩ (fun i=>⟨?_,?_⟩) i
    · intro j
      exact Fin.cases (by change (0:R)≤1;grind only) (fun _=>AwgnFieldToolkit.le_refl) j
    · change finSum (Fin.cases (1:R) (fun _ : Fin 1=>0))=1
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change (1:R)+(0+0)=1
      grind only
  have mEq : ∀ i,coordinates (sites i) (ref i)=U i := by
    intro i
    refine Fin.cases rfl (fun i=>?_) i
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)*X i j+(0*X i j+0)=X i j
    grind only
  have H := weighted_centroid_deficit_dominates_individual (sites (g i)) (sites (g j))
    (ref (g i)) (ref (g j)) K (wgt _).1 (wgt _).1 (wgt _).2 (wgt _).2 (allCap _ _ ne)
  rw [mEq,mEq] at H
  exact ⟨H.1,by simpa only [recA,recR] using H.2 (localPos i) (localPos j)⟩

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
