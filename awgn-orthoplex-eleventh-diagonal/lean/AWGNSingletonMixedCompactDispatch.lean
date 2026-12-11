import AWGNResidualAntipodalDirection
import AWGNResidualFiniteLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1300000 in
theorem mixed_source_projection_compact_dispatch {n k : Nat}
    (U P S Rm : Nat→Fin (n+3)→R) (F : Nat→Fin k→Fin (n+3)→R)
    (W Y : Nat→Fin n→Fin (n+3)→R)
    (b u a : Nat→R) (g : Nat→Fin n→R) (K : R)
    (e q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (Y0 : Fin n→Fin (n+3)→R) (g0 : Fin n→R)
    (own : Fin n→Prop)
    (al : RealConverges a 0) (bn : ∀ t,0≤b t) (a0 : ∀ t,0≤a t)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (basisVec (Fin.castAdd 3 i) j))
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (g0 i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤
       a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (RmL : ∀ j,RealConverges (fun t=>Rm t j) (e j))
    (pb : ∀ t,dot (Rm t) (P t)=0)
    (ul : RealConverges u 0) (u0 : ∀ t,0≤u t)
    (qL : ∀ j,RealConverges (fun t=>u t*S t j) (q j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (qh : InCommonNormalPlane e q) (qp : 0<dot q q)
    (zh : ∀ i,InCommonNormalPlane e (z i)) (pol : ∀ i,dot q (z i)≤0)
    (S_cap : ∀ t,dot (U t) (S t)≤K) (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (S_err : ∀ t,realAbs (dot (U t) (S t)-dot (P t) (S t))≤a t*(K-dot (U t) (S t)))
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (MixedMacroLimitEdges (fun t=>U (σ t)) (fun t=>F (σ t)) ∨
       ∃ c:R,0<c ∧
         (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0 *P (σ t) j) (-(c*q j))) ∧
         RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0) 0 ∧
         (∀ i,dot q (z i)=0) ∧
         (∃ x : Fin k→R,(∀ i j,dot (z i) (z j)=x i*x j) ∧ ∃ i j,x i*x j<0)) := by
  let X := fun t (_ : Fin 1)=>P t
  obtain ⟨σ,hσ,ω,v,box,wl,vl,mass,_,_⟩ := simultaneous_compact_mixed_scale X
  let w := fun t=>compactSiteWeight (X (σ t)) 0
  have wn t : 0≤w t := AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  have L (g : Nat→R) (l : R) (h : RealConverges g l) := limit_along_strict_steps g l h σ hσ
  have head i : v 0 (Fin.castAdd 3 i)=0 := by
    have T := own_rows_compact_profile_normal (fun t=>U (σ t)) (fun t=>P (σ t))
      (fun t=>W (σ t)) (fun t=>Y (σ t))
      (fun t=>g (σ t)) w (fun t=>a (σ t)) (fun t=>b (σ t)) K (ω 0) (v 0)
      (fun i=>basisVec (Fin.castAdd 3 i)) Y0 g0 own (wl 0) wn (L _ _ al) (fun t=>bn (σ t))
      (vl 0) (fun i j=>L _ _ (WL i j)) (fun t=>own0 (σ t)) (fun t=>gp (σ t))
      (fun i h=>L _ _ (gl i h)) (fun i h=>L _ _ (bl i h)) (fun i h j=>L _ _ (YL i h j))
      (fun t=>cap (σ t)) (fun t=>err (σ t)) (fun t=>axis (σ t)) i
    rwa [dot_comm,basis_dot] at T
  have ax : dot e (v 0)=0 := by
    have H := limit_dot _ _ _ _ (fun j=>L _ _ (RmL j)) (vl 0)
    have E : (fun t=>dot (Rm (σ t)) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,pb,AwgnFieldToolkit.mul_zero]
    rw [E] at H
    exact limit_unique _ _ _ H (limit_const 0)
  have H := mixed_macro_limit_selector_or_degenerate (fun t=>U (σ t)) (fun t=>P (σ t)) (fun t=>S (σ t)) (fun t=>F (σ t))
    w (fun t=>u (σ t)) (fun t=>a (σ t)) K (ω 0) e (v 0) q z (box 0).1
    (wl 0) (L _ _ ul) wn (fun t=>u0 (σ t)) (fun t=>a0 (σ t)) (L _ _ al)
    (vl 0) (fun j=>L _ _ (qL j)) (fun i j=>L _ _ (fL i j)) eh ep ⟨head,ax⟩ qh qp zh pol
    (fun t=>S_cap (σ t)) (fun t=>F_cap (σ t)) (fun t=>S_err (σ t)) (fun t=>F_err (σ t))
  refine ⟨σ,hσ,?_⟩
  rcases H with B|⟨Wo,Vq,D,bad⟩
  · exact Or.inl B
  · right
    have M := mass 0
    rw [Wo,AwgnFieldToolkit.zero_add] at M
    have vp : 0<dot (v 0) (v 0) := by
      have A := AwgnFieldProjection.dot_self_nonneg (v 0)
      by_cases B : dot (v 0) (v 0)=0
      · have Vz := AwgnFieldProjection.dot_self_eq_zero _ B
        rw [funext Vz] at M
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
        grind only
      · grind only
    obtain ⟨c,cp,E⟩ := degenerate_nonacute_nonzero_is_antipodal q (v 0) qp vp Vq D
    have VP i : dot (v 0) (z i)≤0 :=
      compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t)) (fun t=>F (σ t) i)
        w (fun _=>1) (fun t=>a (σ t)) K (ω 0) 1 (v 0) (z i)
        (wl 0) (limit_const 1) (by rw [Wo,AwgnFieldToolkit.zero_mul]) wn (fun _=>by grind only)
        (L _ _ al) (vl 0) (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using L _ _ (fL i j))
        (fun t=>F_cap (σ t) i) (fun t=>F_err (σ t) i)
    obtain ⟨pol0,x,xs⟩ := opposite_polar_common_line e q (v 0) z c cp eh ep qh qp zh E pol VP
    obtain ⟨i,j,hij⟩ := bad
    refine ⟨c,cp,fun j=>by have J:=vl 0 j;rwa [E j] at J,by have J:=wl 0;rwa [Wo] at J,pol0,x,xs, i,j,?_⟩
    rwa [xs] at hij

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
