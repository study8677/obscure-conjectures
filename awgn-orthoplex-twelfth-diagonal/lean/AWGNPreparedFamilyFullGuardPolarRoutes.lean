import AWGNPreparedFamilyRelativeScores
import AWGNBoundedAnyFamilyFullPolarCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 10000000 in
theorem prepared_block_family_full_guard_polar_routes {m n h b k f : Nat} (a : Fin k→Nat)
    (W : Nat→Fin n→Fin (h+b)→R) (Z : Nat→CentroidBlock m→Fin (h+b)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin k)→Fin (a i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin k)→Fin (a i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j u,F i≠A j u)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K)
    (y : Fin f→Fin (h+b)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (H : Fin h→Fin (h+b)→R) (HI : CoordinateIndependent H)
    (D : Fin b→Fin (h+b)→R) (DI : CoordinateIndependent D)
    (orth : ∀ i j,dot (H i) (D j)=0)
    (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (Ω : Fin k→R) (x : Fin k→Fin (h+b)→R)
    (m0 : ∀ i,Ω i+coordSize (x i)=1)
    (xn : ∀ i j,dot (H i) (x j)=0) (yn : ∀ i j,dot (H i) (y j)=0)
    (xp : ∀ i j,dot (D i) (x j)≤0) (yp : ∀ i j,dot (D i) (y j)≤0) :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let Rf := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0
    (∀ i,RealConverges (fun t=>w t i) (Ω i)) →
    (∀ i j,RealConverges (fun t=>w t i*Rf t i j) (x i j)) →
    let M : Nat→Fin (k+f)→Fin (h+b)→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
    HasTargetDotEdges (k+f) M ∨
    (∃ i : Fin k,Ω i=0 ∧ ∃ c : Fin b→R,(∀ a,0≤c a) ∧
      x i=(fun l=> -(coordinates D c l)) ∧
      (∃ a,0<c a) ∧
      (∀ a a',c a=0→0<c a'→dot (D a) (D a')=0) ∧
      (∀ a,0<c a→∀ j,i≠j→dot (D a) (x j)=0) ∧
      (∀ a,0<c a→∀ j,dot (D a) (y j)=0)) := by
  intro U Rf w wL xL M
  let u : Fin (k+f)→Fin (h+b)→R := Fin.addCases x y
  let V : Nat→Fin (k+f)→Fin (h+b)→R := fun t=>Fin.addCases (Rf t) (fun i=>Z t (F i))
  let wt : Nat→Fin (k+f)→R := fun t=>Fin.addCases (w t) (fun _ : Fin f=>1)
  let Wgt : Fin (k+f)→R := Fin.addCases Ω (fun _ : Fin f=>1)
  have wp t i : 0≤wt t i := Fin.addCases (motive:=fun i=>0≤wt t i)
    (fun j=>by simpa only [wt,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>Rf t j) 0))
    (fun _=>by simp only [wt,Fin.addCases_right];grind only) i
  have wl i : RealConverges (fun t=>wt t i) (Wgt i) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>wt t i) (Wgt i))
    (fun j=>by simpa only [wt,Wgt,Fin.addCases_left] using wL j)
    (fun j=>by simpa only [wt,Wgt,Fin.addCases_right] using limit_const (1:R)) i
  have w0 i : 0≤Wgt i := limit_preserves_le _ _ _ _ (limit_const 0) (wl i) ⟨0,fun t _=>wp t i⟩
  have ul i l : RealConverges (fun t=>wt t i*V t i l) (u i l) := Fin.addCases
    (motive:=fun i=>RealConverges (fun t=>wt t i*V t i l) (u i l))
    (fun j=>by simpa only [wt,V,u,Fin.addCases_left] using xL j l)
    (fun j=>by simpa only [wt,V,u,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yL j l) i
  have un i j : dot (H i) (u j)=0 := Fin.addCases (motive:=fun j=>dot (H i) (u j)=0)
    (fun j=>by simpa only [u,Fin.addCases_left] using xn i j)
    (fun j=>by simpa only [u,Fin.addCases_right] using yn i j) j
  have up i j : dot (D i) (u j)≤0 := Fin.addCases (motive:=fun j=>dot (D i) (u j)≤0)
    (fun j=>by simpa only [u,Fin.addCases_left] using xp i j)
    (fun j=>by simpa only [u,Fin.addCases_right] using yp i j) j
  have um i : Wgt i=0→∃ l,u i l≠0 := by
    refine Fin.addCases (motive:=fun i=>Wgt i=0→∃ l,u i l≠0) ?_ ?_ i
    · intro j h
      have h : Ω j=0 := by simpa only [Wgt,Fin.addCases_left] using h
      simp only [u,Fin.addCases_left]
      apply Classical.byContradiction
      intro H
      have E : x j=(fun _=>0) := funext (fun l=>Classical.byContradiction (fun e=>H ⟨l,e⟩))
      have Q := m0 j
      rw [h,E] at Q
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Q
      grind only
    · intro j h
      have X : (1:R)=0 := by simpa only [Wgt,Fin.addCases_right] using h
      grind only
  have rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (V t i) (V t j)) K :=
    prepared_block_family_relative_scores a W Z o good s K S sp A ag aa α αp αm P F fg fa cap
  rcases bounded_or_active_support_full_polar_any_family H HI D DI orth off M V K wt Wgt u wp w0 wl ul um un up rel
    with target|⟨i,iz,c,c0,ce,act,sep,perp⟩
  · exact Or.inl target
  · have side : (∃ j : Fin k,i=Fin.castAdd f j) ∨ ∃ j : Fin f,i=Fin.natAdd k j :=
      Fin.addCases (motive:=fun i=>(∃ j : Fin k,i=Fin.castAdd f j) ∨ ∃ j : Fin f,i=Fin.natAdd k j)
        (fun j=>Or.inl ⟨j,rfl⟩) (fun j=>Or.inr ⟨j,rfl⟩) i
    rcases side with ⟨j,rfl⟩|⟨j,rfl⟩
    · refine Or.inr ⟨j,?_,c,c0,?_,act,sep,?_,?_⟩
      · simpa only [Wgt,Fin.addCases_left] using iz
      · simpa only [u,Fin.addCases_left] using ce
      · intro a h j' ne
        have J : Fin.castAdd f j≠Fin.castAdd f j' := fun e=>ne (Fin.ext (congrArg (fun i : Fin (k+f)=>i.val) e))
        simpa only [u,Fin.addCases_left] using perp a h _ J
      · intro a h j'
        have J : Fin.castAdd f j≠Fin.natAdd k j' := by
          intro e
          have M := congrArg (fun i : Fin (k+f)=>i.val) e
          change j.val=k+j'.val at M
          have T:=j.isLt
          omega
        simpa only [u,Fin.addCases_right] using perp a h _ J
    · have X : (1:R)=0 := by simpa only [Wgt,Fin.addCases_right] using iz
      grind only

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
