import AWGNPairBoundedExteriorScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec)
open AwgnBisection (StrictSteps)

/-- Compactify the first projected macro without assuming boundedness
or comparable rates for any exterior owner block. Its entire compact
profile lies in the two-dimensional normal plane. -/
theorem opposite_owner_macro_compact_plane_universalResidual {n zdim : Nat}
    (U P Rm : Nat→Fin (n+zdim)→R) (W Y : Nat→Fin n→Fin (n+zdim)→R)
    (W0 Y0 : Fin n→Fin (n+zdim)→R) (g : Nat→Fin n→R) (gL : Fin n→R)
    (a b : Nat→R) (K : R) (own : Fin n→Prop)
    (Rot : FixedOrthogonalMap (n+zdim)) (e : Fin (n+zdim)→R)
    (rot : ∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd zdim i))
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
    (rl : ∀ j,RealConverges (fun t=>Rm t j) (e j))
    (rz : ∀ t,dot (Rm t) (P t)=0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∃ lambda0 : R,∃ v : Fin (n+zdim)→R,
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
      0≤lambda0 ∧ RealConverges w lambda0 ∧
      (∀ j,RealConverges (fun t=>w t*P (σ t) j) (v j)) ∧
      lambda0+coordSize v=1 ∧ (∀ i : Fin n,Rot.run v (Fin.castAdd zdim i)=0) ∧ dot (Rot.run e) (Rot.run v)=0 := by
  let Array := fun t (_ : Fin 1)=>P t
  obtain ⟨σ,hσ,ω,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale Array
  let weight := fun t=>compactSiteWeight (Array (σ t)) 0
  have L (x : Nat→R) (l : R) (h : RealConverges x l) :=
    limit_along_strict_steps x l h σ hσ
  have norm := own_rows_compact_profile_normal (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>W (σ t)) (fun t=>Y (σ t)) (fun t=>g (σ t)) weight
    (fun t=>a (σ t)) (fun t=>b (σ t)) K (ω 0) (v 0) W0 Y0 gL own
    (wl 0) (fun t=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (L _ _ al)
    (fun t=>b0 (σ t)) (vl 0) (fun i j=>L _ _ (WL i j)) (fun t=>own0 (σ t))
    (fun t=>gp (σ t)) (fun i ni=>L _ _ (gl i ni)) (fun i ni=>L _ _ (bl i ni))
    (fun i ni j=>L _ _ (YL i ni j)) (fun t=>cap (σ t)) (fun t=>err (σ t)) (fun t=>axis (σ t))
  have Pv : dot e (v 0)=0 := by
    have H := limit_dot _ _ _ _ (fun j=>L _ _ (rl j)) (vl 0)
    have Z : (fun t=>dot (Rm (σ t)) (fun j=>weight t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,rz,AwgnFieldToolkit.mul_zero]
    rw [Z] at H
    exact limit_unique _ _ _ H (limit_const 0)
  refine ⟨σ,hσ,ω 0,v 0,(box 0).1,wl 0,vl 0,mass 0,?_,?_⟩
  · intro i
    have E := Rot.dot_preserve (W0 i) (v 0)
    rw [rot,dot_comm,basis_dot,norm i] at E
    exact E
  · rw [Rot.dot_preserve,Pv]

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
