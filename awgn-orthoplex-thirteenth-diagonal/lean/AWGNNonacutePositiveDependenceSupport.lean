import AWGNOneDivergentMacroGuardCensus
import AWGNPolarComplementGuardTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg)

set_option maxHeartbeats 10000000 in
theorem dependent_nonacute_has_positive_support {m d : Nat}
    (D : Fin m→Fin d→R)
    (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (dep : ¬CoordinateIndependent D) :
    ∃ c : Fin m→R,(∀ i,0≤c i) ∧ (∃ i,0<c i) ∧ coordinates D c=(fun _=>0) ∧
      (∀ i j,c i=0→0<c j→dot (D i) (D j)=0) ∧
      ∀ x:Fin d→R,(∀ i,dot (D i) x≤0)→∀ i,0<c i→dot (D i) x=0 := by
  classical
  have ex : ∃ c : Fin m→R,coordinates D c=(fun _=>0) ∧ ∃ i,c i≠0 := by
    apply Classical.byContradiction
    intro E
    apply dep
    intro c cz i
    apply Classical.byContradiction
    intro nz
    exact E ⟨c,funext cz,i,nz⟩
  obtain ⟨a,rel,j,jz⟩ := ex
  let p := fun i=>if 0<a i then a i else 0
  let q := fun i=>if 0<a i then 0 else -(a i)
  have p0 i : 0≤p i := by dsimp [p];split <;> grind only
  have q0 i : 0≤q i := by dsimp [q];split <;> grind only
  have pq i : p i*q i=0 := by dsimp [p,q];split <;> grind only
  have pqD : coordinates D p=coordinates D q := by
    funext k
    have H := congrFun rel k
    change finSum (fun i=>a i*D i k)=0 at H
    have E : (fun i=>a i*D i k)=(fun i=>p i*D i k-q i*D i k) := by
      funext i;dsimp [p,q];split <;> grind only
    rw [E,AwgnFieldProjection.finSum_sub] at H
    change finSum _=finSum _
    grind only
  have cross : dot (coordinates D p) (coordinates D q)≤0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    have Sum := AwgnFieldProjection.finSum_le (fun i=>q i*dot (coordinates D p) (D i)) (fun _=>0) (fun i=>by
      rw [dot_comm (coordinates D p),AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_scale]
      have H := AwgnFieldProjection.finSum_le (fun j=>q i*(p j*dot (D i) (D j))) (fun _=>0) (fun j=>by
        by_cases e : i=j
        · subst j;have T:=pq i;grind only
        · have T:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left (off i j e) (mul_nonneg (q0 i) (p0 j))
          grind only)
      rwa [AwgnFieldProjection.finSum_zero] at H)
    rwa [AwgnFieldProjection.finSum_zero] at Sum
  have Zp : coordinates D p=(fun _=>0) := by
    rw [←pqD] at cross
    have N := AwgnFieldProjection.dot_self_nonneg (coordinates D p)
    exact funext (AwgnFieldProjection.dot_self_eq_zero _ (by grind only))
  have Zq : coordinates D q=(fun _=>0) := pqD.symm.trans Zp
  have pos : ∃ c : Fin m→R,(∀ i,0≤c i) ∧ (∃ i,0<c i) ∧ coordinates D c=(fun _=>0) := by
    by_cases h : 0<a j
    · refine ⟨p,p0,⟨j,?_⟩,Zp⟩
      simp only [p,h,ite_true]
    · refine ⟨q,q0,⟨j,?_⟩,Zq⟩
      simp only [q,h,ite_false]
      grind only
  obtain ⟨c,c0,cp,cz⟩ := pos
  have zN i : 0≤dot (D i) (coordinates D c) := by
    rw [cz,AwgnFieldProjection.dot_zero_right]
    exact AwgnFieldToolkit.le_refl
  refine ⟨c,c0,cp,cz,fun i j=>nonacute_polar_unused_orthogonal D c c0 off zN i j,?_⟩
  intro x xp i ip
  have rep : (fun _ : Fin d=>(0:R))=(fun j=> -(coordinates D c j)) := by
    rw [cz];funext j;grind only
  apply polar_guard_blocks_every_positive_coordinate D c x (fun _=>0) c0 rep xp ?_ i ip
  rw [AwgnFieldProjection.dot_zero_right]
  exact AwgnFieldToolkit.le_refl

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
