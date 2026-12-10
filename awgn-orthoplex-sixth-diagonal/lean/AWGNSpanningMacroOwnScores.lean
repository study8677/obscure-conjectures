import AWGNPhysicalSimplexOwnerCompactCrossPacket
import AWGNWeightedDependentMacroEnergy
import AWGNFiniteSubsequenceSynchronization
import AWGNHeavySpanningPolarZero

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent dot_coordinates)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

theorem positive_dependency_orthogonal_first {d k : Nat}
    (v : Fin (k+1)→Fin d→R) (l : Fin (k+1)→R) (lp : 0<l 0)
    (zero : coordinates v l=(fun _=>0)) (x : Fin d→R)
    (tail : ∀ i : Fin k,dot (v i.succ) x=0) : ∀ i,dot (v i) x=0 := by
  have S := congrArg (fun u=>dot x u) zero
  rw [dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at S
  have T : (fun i : Fin k=>l i.succ*dot x (v i.succ))=(fun _=>0) := by
    funext i
    rw [dot_comm x,tail,AwgnFieldToolkit.mul_zero]
  rw [T,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,dot_comm x] at S
  have H := div_mul_cancel (a:=1) (show l 0≠0 by grind only)
  have Q := congrArg (fun t:R=>t*(1/l 0)) S
  exact Fin.cases (by grind only) tail

/-- Only the local projection and its two relative-error estimates
are retained after a spanning singular component has compact limit zero. -/
structure OwnMacroZeroOn {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R) (owner : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (A : Fin a→CentroidBlock m)
    (s : Nat→R) (K S : R) (τ : Nat→Nat) where
  rows : Nat
  p : Fin rows→Fin n
  loc : Fin rows→Fin a
  po : ∀ i,owner (p i)=A (loc i)
  h : ∀ t,CoordinateIndependent (fun j=>W (τ t) (p j))
  α : Nat→Fin a→R
  α0 : ∀ t i,0≤α t i
  α1 : ∀ t,finSum (α t)=1
  e : Nat→R
  b : Nat→R
  aerr : Nat→R
  aerr0 : ∀ t,0≤aerr t
  aerrL : RealConverges aerr 0
  e0 : ∀ t,0≤e t
  eL : RealConverges e S
  b0 : ∀ t,0≤b t
  bL : RealConverges (fun t=>s (τ t)*s (τ t)*b t) 0
  ext : ∀ t B,good B→(∀ j,B≠A j)→
    let U := coordinates (fun i=>Z (τ t) (A i)) (α t)
    let P := orthogonalResidual (fun j=>W (τ t) (p j)) (h t) U
    dot U (Z (τ t) B)≤K ∧
    realAbs (dot U (Z (τ t) B)-dot P (Z (τ t) B))≤aerr t*(K-dot U (Z (τ t) B))
  axis : ∀ t i,(∀ j,owner i≠A j)→
    let U := coordinates (fun i=>Z (τ t) (A i)) (α t)
    let P := orthogonalResidual (fun j=>W (τ t) (p j)) (h t) U
    realAbs (dot (W (τ t) i) P)≤s (τ t)*e t*(K-dot U (Z (τ t) (owner i)))
  budget : ∀ t i,
    realAbs (projectionCoefficients (fun j=>W (τ t) (p j)) (h t)
      (coordinates (fun i=>Z (τ t) (A i)) (α t)) i)≤s (τ t)*b t*α t (loc i)
  vanish : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (h t)
    (coordinates (fun i=>Z (τ t) (A i)) (α t)) j) 0

theorem own_macro_zero_further {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (A : Fin a→CentroidBlock m) (s : Nat→R) (K S : R) (τ σ : Nat→Nat)
    (σs : StrictSteps σ) (P : OwnMacroZeroOn W Z o good A s K S τ) :
    Nonempty (OwnMacroZeroOn W Z o good A s K S (fun t=>τ (σ t))) := by
  have L (X : Nat→R) (a : R) (h : RealConverges X a) := limit_along_strict_steps X a h σ σs
  exact ⟨⟨P.rows,P.p,P.loc,P.po,fun t=>P.h (σ t),fun t=>P.α (σ t),
    fun t=>P.α0 (σ t),fun t=>P.α1 (σ t),fun t=>P.e (σ t),fun t=>P.b (σ t),fun t=>P.aerr (σ t),
    fun t=>P.aerr0 (σ t),L _ _ P.aerrL,fun t=>P.e0 (σ t),L _ _ P.eL,fun t=>P.b0 (σ t),L _ _ P.bL,
    fun t=>P.ext (σ t),fun t=>P.axis (σ t),fun t=>P.budget (σ t),
    fun j=>L _ _ (P.vanish j)⟩⟩

set_option maxHeartbeats 4300000 in
theorem physical_spanning_component_single_zero_macro {m n q : Nat} (k : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin q)→Fin (k i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R)
    (l : (i : Fin q)→Fin (k i+1)→R) (lp : ∀ i j,0<l i j)
    (lm : ∀ i,finSum (l i)=1) (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (az : ∀ i j,ω (A i j)=0)
    (pick : Fin 3→Sigma (fun i : Fin q=>Fin (k i+1)))
    (eind : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (ix : Fin q)
    (aff : ∀ c : Fin (k ix+1)→R,finSum c=0→coordinates (fun i=>v (A ix i)) c=(fun _=>0)→∀ i,c i=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ,StrictSteps τ ∧ Nonempty (OwnMacroZeroOn W Z o good (A ix) s K S τ) := by
  intro inv wl vl
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hi,_,own,same,coarse,xc,sm,sharp,xy,cap⟩ := frame
  obtain ⟨τ,τs,r,p,ρ,po,h,α,lam,LA,ap,am,LA0,LAi,LAl,lamP,lamL,denP,density,yl,
      a,a0,al,err,e,Bcoef,e0,eL,B0,BL,axis,co,L,vM,L0,wL,mL,mass,wn,en⟩ :=
    physical_simplex_owner_compact_cross_packet W W0 hi WL o (A ix) Z good og (ag ix) s K H Q S G
      s0 H0 Q0 S0 G0 ω v (fun i=>v (A ix i)) (l ix) (lp ix) (lm ix) (lz ix) aff
      (fun i=>vl _ (ag ix i)) wl vl shr coarse xc sm sharp xy cap
  let U := fun t=>coordinates (fun i=>Z (τ t) (A ix i)) (α t)
  let P := fun t=>orthogonalResidual (fun j=>W (τ t) (p j)) (h (τ t)) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have TL (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h τ τs
  have norm D (dg : good D) j : dot (W0 j) (v D)=0 := by
    have mm : RealConverges (fun t=>inv t D*centroidRawProfile (Z t D)) 1 := by
      have E : (fun t=>inv t D*centroidRawProfile (Z t D))=(fun _=>1) := funext (fun _=>compact_weight_profile_mass _ _)
      rw [E];exact limit_const 1
    have rearr (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
    exact normalized_physical_owner_orthogonality W W0 WL (fun t j=>centroidRawProfile (Z t (o j))) s Q
      (fun i=>shr _ (og i)) (fun t=>Z t D) (fun t=>inv t D) (fun t=>centroidRawProfile (Z t D)) (v D) 1
      (fun t=>le_of_lt (compact_weight_positive _ _)) mm (vl D dg)
      (fun t j=>by rw [←rearr Q (s t) (centroidRawProfile (Z t D)) (centroidRawProfile (Z t (o j)))];exact xc t D dg j) j
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>centroidRawProfile (Z t (o i))) s H
    (fun i=>shr _ (og i)) (fun t i j=>by have H:=coarse t i j;grind only)
  have pol i j : dot (v (A i j)) vM≤0 := by
    by_cases hi : i=ix
    · subst i
      rw [positive_dependency_orthogonal_first (fun j=>v (A ix j)) (l ix) (lp ix 0) (lz ix) vM en j]
      exact AwgnFieldToolkit.le_refl
    · have B0 : RealConverges (fun t=>inv (τ t) (A i j)) 0 := by
        have H := TL _ _ (wl _ (ag i j))
        rwa [az] at H
      have no k : A i j≠A ix k := dis i ix hi j k
      rw [dot_comm]
      exact compact_polar_from_relative_scores U P (fun t=>Z (τ t) (A i j)) w (fun t=>inv (τ t) (A i j)) a K L 0
        vM (v (A i j)) wL B0 (AwgnFieldToolkit.mul_zero L)
        (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
        al mL (fun j'=>TL _ _ (vl _ (ag i j) j')) (fun t=>(err t _ (ag i j) no).1)
        (fun t=>(err t _ (ag i j) no).2)
  have R' := codim_three_component_polar_macro_limit (fun i=>k i+1) W0 (fun i j=>v (A i j))
    l pick vM P w L Wo Woo (fun t=>compact_weight_positive _ _) wL mL mass wn lp lz
    (fun i j=>norm _ (ag i j)) eind pol
  exact ⟨τ,τs,⟨⟨r,p,ρ,po,fun t=>h (τ t),α,fun t i=>le_of_lt (ap t i),am,e,Bcoef,a,
    a0,al,e0,eL,B0,BL,err,axis,co,R'.2.2⟩⟩⟩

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
