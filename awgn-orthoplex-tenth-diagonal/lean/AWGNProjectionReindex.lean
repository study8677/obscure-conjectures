import AWGNOrthogonalProjection
import AWGNActualAffineBranch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot dot_comm dot_sub dot_coordinates dot_self_eq_zero
  coordinates CoordinateIndependent)

theorem fin_sum_reindex {n : Nat} (p q : Fin n→Fin n)
    (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i) (f : Fin n→R) :
    finSum (fun i=>f (p i))=finSum f := by
  have D : List.Nodup ((List.finRange n).map p) := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    intro i j ne E
    exact ne ((hp i).symm.trans ((congrArg q E).trans (hp j)))
  have M : ((List.finRange n).map p).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup D (List.nodup_finRange n)).mpr
    intro i
    constructor
    · intro
      exact List.mem_finRange i
    · intro
      exact List.mem_map.mpr ⟨q i,List.mem_finRange _,hq i⟩
  simpa only [List.map_map,List.finRange,List.map_ofFn,finSum,Function.comp_def] using fold_perm f M

theorem coordinates_reindex {n d : Nat} (V : Fin n→Fin d→R)
    (p q : Fin n→Fin n) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
    (a : Fin n→R) :
    coordinates (fun i=>V (p i)) a=coordinates V (fun j=>a (q j)) := by
  funext j
  have S := fin_sum_reindex p q hp hq (fun i=>a (q i)*V i j)
  simp only [hp] at S
  exact S

theorem coordinate_independent_reindex {n d : Nat} (V : Fin n→Fin d→R)
    (p q : Fin n→Fin n) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
    (hv : CoordinateIndependent V) : CoordinateIndependent (fun i=>V (p i)) := by
  intro a h i
  change ∀ j,coordinates (fun i=>V (p i)) a j=0 at h
  rw [coordinates_reindex V p q hp hq] at h
  simpa only [hp] using hv _ h (p i)

theorem orthogonal_residual_unique {n d : Nat} (V : Fin n→Fin d→R)
    (h : CoordinateIndependent V) (x z : Fin d→R) (α : Fin n→R)
    (hx : z=(fun j=>x j-coordinates V α j))
    (hz : ∀ i,dot (V i) z=0) :
    orthogonalResidual V h x=z := by
  let P := orthogonalResidual V h x
  let w := fun j=>P j-z j
  have zero i : dot (V i) w=0 := by
    change dot (V i) (fun j=>P j-z j)=0
    rw [dot_sub,hz,orthogonal_residual_spec]
    grind
  have res : w=(fun j=>coordinates V α j-coordinates V (projectionCoefficients V h x) j) := by
    funext j
    dsimp [w,P,orthogonalResidual]
    rw [congrFun hx j]
    grind
  have D (a : Fin n→R) : dot w (coordinates V a)=0 := by
    rw [dot_coordinates]
    simp only [dot_comm w,zero,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have G : dot w w=0 := by
    conv => lhs; arg 2; rw [res]
    rw [dot_sub,D,D]
    grind
  funext j
  have E := dot_self_eq_zero w G j
  change P j=z j
  change P j-z j=0 at E
  grind

theorem orthogonal_residual_reindex {n d : Nat} (V : Fin n→Fin d→R)
    (p q : Fin n→Fin n) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
    (h : CoordinateIndependent V) (hi : CoordinateIndependent (fun i=>V (p i)))
    (x : Fin d→R) :
    orthogonalResidual (fun i=>V (p i)) hi x=orthogonalResidual V h x := by
  let Vp := fun i=>V (p i)
  let α := projectionCoefficients Vp hi x
  let z := orthogonalResidual Vp hi x
  symm
  apply orthogonal_residual_unique V h x z (fun j=>α (q j))
  · unfold z orthogonalResidual
    change (fun j=>x j-coordinates Vp α j)=(fun j=>x j-coordinates V (fun i=>α (q i)) j)
    rw [coordinates_reindex V p q hp hq]
  · intro i
    have G := orthogonal_residual_spec Vp hi x (q i)
    change dot (V (p (q i))) z=0 at G
    rwa [hq] at G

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
