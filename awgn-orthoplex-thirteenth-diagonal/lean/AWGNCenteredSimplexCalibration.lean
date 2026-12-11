import AWGNMovingIndependentProbeCancel
import AWGNMergeOwnProjectionRepresentation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

noncomputable def simplexCenterWeight {a : Nat} (α q : Fin a→R) : Fin a→R :=
  fun i=>q i + (-(finSum q))*α i

noncomputable def simplexCenterColumns {a d : Nat}
    (P : Fin a→Fin d→R) (α I : Fin a→R) : Fin a→Fin d→R :=
  fun i j=>I i*P i j + (-(I i))*coordinates P α j

theorem simplex_center_weight_has_zero_sum {a : Nat} (α q : Fin a→R) (ha : finSum α=1) :
    finSum (simplexCenterWeight α q)=0 := by
  unfold simplexCenterWeight
  rw [AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale,ha]
  grind only

theorem simplex_center_coordinate_identity {a d : Nat} (P : Fin a→Fin d→R) (α I h : Fin a→R) :
    coordinates P (simplexCenterWeight α (fun i=>h i*I i)) =
      coordinates (simplexCenterColumns P α I) h := by
  funext j
  let total := finSum (fun i=>h i*I i)
  let U := coordinates P α j
  change finSum (fun i=>(h i*I i+(-total)*α i)*P i j)=
    finSum (fun i=>h i*(I i*P i j+(-(I i))*U))
  have L : (fun i=>(h i*I i+(-total)*α i)*P i j)=
      (fun i=>h i*(I i*P i j)+(-total)*(α i*P i j)) := by funext i;grind only
  have Q : (fun i=>h i*(I i*P i j+(-(I i))*U))=
      (fun i=>h i*(I i*P i j)+(-U)*(h i*I i)) := by funext i;grind only
  rw [L,Q,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_add,
      AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_scale]
  change _+(-total)*U=_+(-U)*total
  grind only

theorem simplex_center_columns_keep_heavy_limits {a d : Nat}
    (P : Nat→Fin a→Fin d→R) (α I : Nat→Fin a→R) (w : Nat→R)
    (v : Fin a→Fin d→R) (u : Fin d→R) (wp : ∀ t,0<w t)
    (invRoom : ∀ i,RealConverges (fun t=>I t i/w t) 0)
    (colL : ∀ i j,RealConverges (fun t=>I t i*P t i j) (v i j))
    (macroL : ∀ j,RealConverges (fun t=>w t*coordinates (P t) (α t) j) (u j)) :
    ∀ i j,RealConverges (fun t=>simplexCenterColumns (P t) (α t) (I t) i j) (v i j) := by
  intro i j
  have E t : (I t i/w t)*(w t*coordinates (P t) (α t) j)=I t i*coordinates (P t) (α t) j := by
    have C := AwgnFieldToolkit.div_mul_cancel (a:=I t i) (show w t≠0 by have H:=wp t;grind only)
    grind only
  have h := limit_mul _ _ _ _ (invRoom i) (macroL j)
  simp only [AwgnFieldToolkit.zero_mul,E] at h
  have hn := limit_neg _ _ h
  have L := limit_add _ _ _ _ (colL i j) hn
  have lim : v i j + - (0:R)=v i j := by grind only
  rw [lim] at L
  have M : (fun t=>simplexCenterColumns (P t) (α t) (I t) i j)=
      (fun t=>I t i*P t i j + -(I t i*coordinates (P t) (α t) j)) := by
    funext t
    unfold simplexCenterColumns
    grind only
  rwa [M]

theorem simplex_center_weight_ratio_tends_zero {a : Nat}
    (α I h : Nat→Fin a→R) (w : Nat→R) (c : Fin a→R)
    (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t)
    (normRoom : ∀ i,RealConverges (fun t=>I t i/w t) 0)
    (fineRoom : ∀ i,RealConverges (fun t=>I t i/(w t*α t i)) 0)
    (hL : ∀ i,RealConverges (fun t=>h t i) (c i)) :
    ∀ i,RealConverges (fun t=>simplexCenterWeight (α t) (fun j=>h t j*I t j) i/(w t*α t i)) 0 := by
  have sumL : RealConverges (fun t=>finSum (fun j=>h t j*(I t j/w t))) 0 := by
    have H := limit_finSum _ _ (fun j=>limit_mul _ _ _ _ (hL j) (normRoom j))
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] using H
  intro i
  have LK := limit_mul _ _ _ _ (hL i) (fineRoom i)
  have E t : simplexCenterWeight (α t) (fun j=>h t j*I t j) i/(w t*α t i)=
      h t i*(I t i/(w t*α t i)) + (-(finSum (fun j=>h t j*(I t j/w t)))) := by
    have nz : w t≠0 := by have H:=wp t;grind only
    have dp := AwgnFieldToolkit.mul_pos (wp t) (ap t i)
    have nz' : w t*α t i≠0 := by grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=I t i) nz'
    have FA : finSum (fun j=>h t j*(I t j/w t))*w t=finSum (fun j=>h t j*I t j) := by
      rw [AwgnFieldToolkit.mul_comm,←AwgnFieldProjection.finSum_scale]
      congr 1
      funext j
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=I t j) nz
      grind only
    have Q := AwgnFieldToolkit.div_mul_cancel
      (a:=simplexCenterWeight (α t) (fun j=>h t j*I t j) i) nz'
    have Z0 : (simplexCenterWeight (α t) (fun j=>h t j*I t j) i/(w t*α t i)-
      (h t i*(I t i/(w t*α t i)) + (-(finSum (fun j=>h t j*(I t j/w t))))))*(w t*α t i)=0 := by
      unfold simplexCenterWeight at *
      grind only
    have X := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz'
    have B := congrArg (fun x:R=>x*((1:R)/(w t*α t i))) Z0
    grind only
  have L := limit_add _ _ _ _ LK (limit_neg _ _ sumL)
  simpa only [E,AwgnFieldToolkit.mul_zero,show -(0:R)=0 by grind only,AwgnFieldToolkit.zero_add] using L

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
