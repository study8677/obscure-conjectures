import AWGNPhysicalOppositePairCompact
import AWGNCommonLineCoordinates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum basisVec)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)
open AwgnBisection (StrictSteps)

/-- A positive dependence forces every polar score to vanish, even
when the ambient space has extra dimensions. -/
theorem positive_dependency_polar_is_orthogonal {k d : Nat}
    (v : Fin k→Fin d→R) (l : Fin k→R) (lp : ∀ i,0<l i)
    (lz : coordinates v l=(fun _=>0)) (x : Fin d→R) (cap : ∀ i,dot (v i) x≤0) :
    ∀ i,dot (v i) x=0 := by
  have L := AwgnFieldProjection.dot_coordinates v l x
  rw [lz,AwgnFieldProjection.dot_zero_right] at L
  intro i
  by_cases he : dot (v i) x=0
  · exact he
  · let charge := fun j=>l j*(-dot (v j) x)
    have cn j : 0≤charge j := mul_nonneg (le_of_lt (lp j)) (by have H:=cap j;grind only)
    have E : charge=(fun j=>(-1:R)*(l j*dot x (v j))) := by
      funext j
      rw [dot_comm x]
      unfold charge
      grind only
    have S : finSum charge=0 := by
      rw [E,AwgnFieldProjection.finSum_scale,←L,AwgnFieldToolkit.mul_zero]
    have H := finite_sum_entry_le charge cn i
    rw [S] at H
    have G : 0<charge i := mul_pos (lp i) (by have Z:=cap i;grind only)
    grind only

set_option maxHeartbeats 1200000 in
/-- Compactify on the exact common normal of two moving tests; the
exterior owner profiles can be heavy and have unrelated rates. -/
theorem owner_macro_compact_two_tests {n d : Nat}
    (U P : Nat→Fin d→R) (Rm : Nat→Fin 2→Fin d→R)
    (W Y : Nat→Fin n→Fin d→R) (W0 Y0 : Fin n→Fin d→R)
    (g : Nat→Fin n→R) (gL : Fin n→R) (a b : Nat→R) (K : R)
    (own : Fin n→Prop) (e : Fin 2→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (al : RealConverges a 0) (b0 : ∀ t,0≤b t)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (gL i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (rl : ∀ i j,RealConverges (fun t=>Rm t i j) (e i j))
    (rz : ∀ t i,dot (Rm t i) (P t)=0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ L : R,∃ v : Fin d→R,
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
      0≤L ∧ RealConverges w L ∧
      (∀ j,RealConverges (fun t=>w t*P (σ t) j) (v j)) ∧
      L+coordSize v=1 ∧ (∀ i,dot (W0 i) v=0) ∧ ∀ i,dot (e i) v=0 := by
  let Arr := fun t (_ : Fin 1)=>P t
  obtain ⟨σ,hσ,ω,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale Arr
  let weight := fun t=>compactSiteWeight (Arr (σ t)) 0
  have L (x : Nat→R) (l : R) (h : RealConverges x l) := limit_along_strict_steps x l h σ hσ
  have norm := own_rows_compact_profile_normal (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>W (σ t)) (fun t=>Y (σ t)) (fun t=>g (σ t)) weight
    (fun t=>a (σ t)) (fun t=>b (σ t)) K (ω 0) (v 0) W0 Y0 gL own
    (wl 0) (fun t=>le_of_lt (compact_weight_positive _ _)) (L _ _ al)
    (fun t=>b0 (σ t)) (vl 0) (fun i j=>L _ _ (WL i j)) (fun t=>own0 (σ t))
    (fun t=>gp (σ t)) (fun i ni=>L _ _ (gl i ni)) (fun i ni=>L _ _ (bl i ni))
    (fun i ni j=>L _ _ (YL i ni j)) (fun t=>cap (σ t)) (fun t=>err (σ t)) (fun t=>axis (σ t))
  refine ⟨σ,hσ,ω 0,v 0,(box 0).1,wl 0,vl 0,mass 0,norm,fun i=>?_⟩
  have H := limit_dot _ _ _ _ (fun j=>L _ _ (rl i j)) (vl 0)
  have Z : (fun t=>dot (Rm (σ t) i) (fun j=>weight t*P (σ t) j))=(fun _=>0) := by
    funext t
    rw [dot_scale_right_real,rz,AwgnFieldToolkit.mul_zero]
  rw [Z] at H
  exact limit_unique _ _ _ H (limit_const 0)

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
