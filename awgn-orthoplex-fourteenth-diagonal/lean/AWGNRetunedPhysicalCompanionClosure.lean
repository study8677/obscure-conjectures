import AWGNPhysicalCompanionOutsideProducts
import AWGNSpanningMacroAllCrossScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt)
open AwgnBisection (StrictSteps)

theorem own_profile_budget_implies_bare_budget {q : Nat}
    (s L : Nat→R) (β N : Nat→Fin q→R)
    (s0 : ∀ t,0≤s t) (L0 : ∀ t,0≤L t)
    (β0 : ∀ t i,0≤β t i) (β1 : ∀ t,finSum (β t)=1)
    (N1 : ∀ t i,1≤N t i)
    (rate : RealConverges (fun t=>s t*s t*L t*finSum (fun i=>β t i*N t i)) 0) :
    RealConverges (fun t=>s t*s t*L t) 0 := by
  have p t : 1≤finSum (fun i=>β t i*N t i) := by
    have H := AwgnFieldProjection.finSum_le (β t) (fun i=>β t i*N t i)
      (fun i=>by have F:=mul_le_mul_of_nonneg_left (N1 t i) (β0 t i);grind only)
    rwa [β1] at H
  apply nonnegative_squeeze_zero _ _ rate
  · intro t;exact mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t)
  · intro t
    have H := mul_le_mul_of_nonneg_left (p t) (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (L0 t))
    grind only

set_option maxHeartbeats 5200000 in
theorem retuned_physical_companion_closure {m n d k r : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (h0W : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (sp : ∀ t,0<s t)
    (M P E : Nat→Fin d→R) (amp : Nat→R) (x : Fin d→R)
    (EN : ∀ t j,dot (E t) (W t j)=0) (EL : ∀ j,RealConverges (fun t=>E t j) (x j))
    (ray : ∀ t j,orthogonalResidual (W t) (frame.2.2.2.2.2.2.2.1 t) (P t) j=amp t*E t j)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (v : Fin 2→Fin d→R)
    (vp : 0<dot x (v 0)) (vn : dot x (v 1)<0)
    (p : Fin r→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (obp : Fin r→Fin 2) (po : ∀ i,o (p i)=B (obp i))
    (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (h0B : CoordinateIndependent (fun j=>W0 (p j)))
    (α inv : Nat→Fin 2→R) (LB : Nat→R)
    (αp : ∀ t j,0<α t j) (α1 : ∀ t,finSum (α t)=1)
    (invp : ∀ t j,0<inv t j) (invL : ∀ j,RealConverges (fun t=>inv t j) 0)
    (density : ∀ j,RealConverges (fun t=>inv t j/α t j) 0)
    (LB0 : ∀ t,0≤LB t)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i)) (fb : ∀ i j,F i≠B j)
    (f : Fin k→Fin d→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (C : Fin k→R) (C0 : ∀ j,0≤C j)
    (live : Fin n→Prop) (isB : Fin n→Bool) (ob : Fin n→Fin 2)
    (bmask : ∀ i,isB i=true→o i=B (ob i)) (covered : ∀ i,isB i=true→∃ j,p j=i)
    (part : ∀ i,isB i=false→live i ∨ ∀ t,dot (P t) (W t i)=0) (liveB : ∀ i,live i→∀ j,o i≠B j)
    (mag : Fin n→R) (mag0 : ∀ i,live i→0≤mag i)
    (lim : Fin n→Fin d→R) (limZ : ∀ i,live i→∀ j,RealConverges (fun t=>Z t (o i) j) (lim i j))
    (a ax : Nat→R) (axLim : R)
    (a0 : ∀ t,0≤a t) (aL : RealConverges a 0) (ax0 : ∀ t,0≤ax t) (axL : RealConverges ax axLim) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let Y := fun t j=>Z t (B j)
    let V0 := fun t=>coordinates (Y t) (α t)
    let Q0 := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (V0 t)
    (∀ t,inv t 0*N t (B 0)≤1) →
    (∀ j l,RealConverges (fun t=>inv t j*Y t j l) (v j l)) →
    (∀ j,RealConverges (fun t=>Q0 t j) 0) →
    (∀ t j,N t (B j)≤LB t*α t j) →
    RealConverges (fun t=>s t*s t*LB t*finSum (fun j=>α t j*N t (B j))) 0 →
    (∀ t j,N t (F j)≤C j) →
    (∀ t i,live i→N t (o i)≤mag i) →
    (∀ t j,dot (M t) (Y t j)≤K ∧ realAbs (dot (M t) (Y t j)-dot (P t) (Y t j))≤a t*(K-dot (M t) (Y t j))) →
    (∀ t j,dot (M t) (Z t (F j))≤K ∧ realAbs (dot (M t) (Z t (F j))-dot (P t) (Z t (F j)))≤a t*(K-dot (M t) (Z t (F j)))) →
    (∀ t i j,o i=B j→realAbs (dot (W t i) (P t))≤s t*ax t*(K-dot (M t) (Y t j))) →
    (∀ J i,live i→∀ c b : Nat→R,∀ bLim : R,
      (∀ t,0≤b t)→RealConverges b bLim→(∀ t,realAbs (c t)≤s (t+J)*b t)→
        RealConverges (fun t=>dot (P (t+J)) (W (t+J) i)*c t) 0) →
    ∃ J : Nat,∃ β : Nat→Fin 2→R,
      (∀ t j,0<β t j) ∧ (∀ t,finSum (β t)=1) ∧
      let V := fun t=>coordinates (Y (t+J)) (β t)
      RealConverges (fun t=>dot (M (t+J)) (V t)) 0 ∧
      (∀ j,RealConverges (fun t=>dot (M (t+J)) (Z (t+J) (F j))) 0) ∧
      ∀ j,RealConverges (fun t=>dot (V t) (Z (t+J) (F j))) 0 := by
  intro N Y V0 Q0 invCap vl QL Bnorm Brate FN magN mB mF mAxis fin
  have hW := frame.2.2.2.2.2.2.2.1
  have s0 := frame.2.1
  have og := frame.2.2.2.2.2.2.1
  have p0 t i := le_of_lt (αp t i)
  obtain ⟨J,β,b1,bbox,Et,QL'⟩ := physical_convex_pair_ray_retune
    (fun t j=>W t (p j)) (fun j=>W0 (p j)) hp h0B (fun i=>WL (p i)) Y E α inv v x (fun _=>0)
    αp invp α1 density vl EL (fun t j=>EN t (p j)) vp vn QL
  let τ := fun t=>t+J
  have T : StrictSteps τ := fun t=>by dsimp [τ];omega
  have sh (X : Nat→R) (a : R) (L : RealConverges X a) : RealConverges (fun t=>X (τ t)) a :=
    convergence_after_common_tail _ _ L J
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let S' := fun t=>s (τ t)
  let U' := fun t=>inv (τ t) 0
  let P' := fun t=>P (τ t)
  let M' := fun t=>M (τ t)
  let E' := fun t=>E (τ t)
  let V := fun t=>coordinates (Y (τ t)) (β t)
  let Qb := fun t=>orthogonalResidual (fun j=>W' t (p j)) (hp (τ t)) (V t)
  have fr := physical_frame_sync_strict Z W o good s K H Q S G frame τ T
  have bp t j := (bbox t j).1
  have b0 t j := le_of_lt (bp t j)
  have box t j := (bbox t j).2
  obtain ⟨bcoef,kB,err,bc0,bcL,k0,kL,e0,eL,Bc,Bax,Bscore⟩ :=
    retuned_companion_own_scores W' Z' o good S' K H Q S G fr B bg p pi obp po (fun t=>hp (τ t))
      (fun t=>α (τ t)) β (fun t=>LB (τ t)) (fun t=>p0 _) b0 b1 (fun _=>LB0 _) box
      (fun _=>Bnorm _) (sh _ _ Brate)
  obtain ⟨h,hp0,hL,hd⟩ := retuned_heavy_density_dominates U' (fun t=>α (τ t) 0) (fun t=>β t 0)
    (fun t=>le_of_lt (invp (τ t) 0)) (fun t=>αp _ _) (sh _ _ (density 0)) (fun t=>(bbox t 0).2.1)
  have Bbare := own_profile_budget_implies_bare_budget s LB α (fun t j=>N t (B j))
    s0 LB0 p0 α1 (fun t j=>site_profile_ge_one (fun _ : Fin 1=>Z t (B j)) 0) Brate
  have LB' : RealConverges (fun t=>S' t*S' t*(2*LB (τ t))) 0 := by
    have Rr := dual_scale_const_limit _ 2 (sh _ _ Bbare)
    have E : (fun t=>2*(s (τ t)*s (τ t)*LB (τ t)))=(fun t=>S' t*S' t*(2*LB (τ t))) := by
      funext t;dsimp [S'];grind only
    rwa [E] at Rr
  have NB t j : N (τ t) (B j)≤(2*LB (τ t))*β t j := by
    have b := mul_le_mul_of_nonneg_left (box t j).1 (LB0 (τ t))
    exact AwgnFieldToolkit.le_trans (Bnorm _ _) (AwgnFieldToolkit.le_trans b (by grind only))
  have parts (i : Fin n) (h : isB i=false) : live i ∨ ∀ t,dot (P' t) (W' t i)=0 := by
    rcases part i h with l|z
    · exact Or.inl l
    · exact Or.inr (fun t=>z (τ t))
  obtain ⟨outV,outU,outF⟩ := physical_companion_outside_products W' W0 Z' o good S' K H Q S G fr h0W
    (fun i j=>sh _ _ (WL i j)) P' Qb V (B 0) (bg 0) U' (fun t=>le_of_lt (invp (τ t) 0))
    F fg C C0 kB err (2*S) k0 kL e0 eL QL'
    live isB parts mag mag0 lim (fun i l j=>sh _ _ (limZ i l j)) (fun t=>invCap (τ t))
    (fun t j=>FN (τ t) j) (fun t i l=>magN (τ t) i l)
    (fun t i l=>Bscore t _ (og i) (liveB i l)) (fun t i l=>Bax t i (liveB i l))
    (fun i l c b z h1 h2 h3=>fin J i l c b z h1 h2 h3)
  have H := physical_companion_score_glue W' Z' o good S' K H Q S G fr W0 h0W (fun i j=>sh _ _ (WL i j))
    (fun t=>sp (τ t)) M' P' E' (fun t=>amp (τ t)) x (v 0) (fun j=>sh _ _ (EL j)) vp
    (fun t j=>ray (τ t) j) (fun t i=>EN (τ t) i) B bg p obp po (fun t=>hp (τ t)) β bp b1
    U' h (fun t=>2*LB (τ t)) (fun t=>le_of_lt (invp (τ t) 0)) (sh _ _ (invL 0)) hp0 hL hd
    (fun t=>mul_nonneg (show (0:R)≤2 by grind only) (LB0 (τ t))) LB'
    F fg f (fun i j=>sh _ _ (fL i j)) C C0 isB ob bmask covered
    (fun t=>a (τ t)) (fun t=>ax (τ t)) bcoef err axLim (fun t=>a0 (τ t)) (sh _ _ aL) (fun t=>ax0 (τ t)) (sh _ _ axL)
    bc0 bcL e0 eL (fun t=>invCap (τ t)) (fun t i=>FN (τ t) i) NB
    (fun j=>sh _ _ (vl 0 j)) QL' Et (fun t j=>mB (τ t) j) (fun t j=>mF (τ t) j) (fun t i j h=>mAxis (τ t) i j h)
    Bc (fun t i=>Bscore t (F i) (fg i) (fb i)) outV outU outF
  exact ⟨J,β,bp,b1,H⟩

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
