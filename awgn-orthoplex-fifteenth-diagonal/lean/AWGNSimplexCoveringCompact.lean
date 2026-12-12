import AWGNPairCoveringOverlapScores
import AWGNPhysicalTriangleCoveringCompactPacket
import AWGNPositiveDependencyClosesProbedMerge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure SimplexCompactCovering {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (s : Nat→R) (K S : R) (v : CentroidBlock m→Fin d→R)
    (τ : Nat→Nat) where
  r : Nat
  p : Fin r→Fin n
  loc : Fin r→Fin a
  po : ∀ i,o (p i)=A (loc i)
  cover : ∀ i,(∃ j,o i=A j)→∃ q,p q=i
  h : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i))
  α : Nat→Fin a→R
  ap : ∀ t i,0<α t i
  am : ∀ t,finSum (α t)=1
  major : Nat→R
  major0 : ∀ t,0≤major t
  majorN : ∀ t i,centroidRawProfile (Z (τ t) (A i))≤major t*α t i
  majorL : RealConverges (fun t=>s (τ t)*s (τ t)*major t*
    finSum (fun i=>α t i*centroidRawProfile (Z (τ t) (A i)))) 0
  e : Nat→R
  b : Nat→R
  coef : Nat→R
  e0 : ∀ t,0≤e t
  eL : RealConverges e 0
  b0 : ∀ t,0≤b t
  bL : RealConverges b S
  coef0 : ∀ t,0≤coef t
  coefL : RealConverges (fun t=>s (τ t)*s (τ t)*coef t) 0
  budget : ∀ t i,realAbs (projectionCoefficients (fun j=>W (τ t) (p j)) (h t)
      (coordinates (fun j=>Z (τ t) (A j)) (α t)) i)≤(s (τ t)*coef t)*α t (loc i)
  ext : ∀ t D,good D→(∀ i,D≠A i)→
    let U := coordinates (fun i=>Z (τ t) (A i)) (α t)
    let P := orthogonalResidual (fun i=>W (τ t) (p i)) (h t) U
    dot U (Z (τ t) D)≤K ∧ realAbs (dot U (Z (τ t) D)-dot P (Z (τ t) D))≤e t*(K-dot U (Z (τ t) D))
  axis : ∀ t i,(∀ j,o i≠A j)→
    let U := coordinates (fun j=>Z (τ t) (A j)) (α t)
    let P := orthogonalResidual (fun j=>W (τ t) (p j)) (h t) U
    realAbs (dot (W (τ t) i) P)≤(s (τ t)*b t)*(K-dot U (Z (τ t) (o i)))
  weight : R
  val : Fin d→R
  weight0 : 0≤weight
  weightL : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>
    orthogonalResidual (fun i=>W (τ t) (p i)) (h t)
    (coordinates (fun i=>Z (τ t) (A i)) (α t))) 0) weight
  valL : ∀ j,RealConverges (fun t=>
    let P := orthogonalResidual (fun i=>W (τ t) (p i)) (h t)
      (coordinates (fun i=>Z (τ t) (A i)) (α t))
    compactSiteWeight (fun _ : Fin 1=>P) 0*P j) (val j)
  mass : weight+coordSize val=1
  Wval : ∀ i,dot (W0 i) val=0
  Aval : ∀ i,dot (v (A i)) val=0


def SimplexCompactCovering.rebase {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (P : SimplexCompactCovering W W0 Z o good A s K S v σ)
    (τ : Nat→Nat) (ts : StrictSteps τ) :
    SimplexCompactCovering (fun t=>W (σ (τ t))) W0 (fun t=>Z (σ (τ t))) o good A
      (fun t=>s (σ (τ t))) K S v id := by
  let L := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h τ ts
  exact ⟨P.r,P.p,P.loc,P.po,P.cover,(fun t=>P.h (τ t)),(fun t=>P.α (τ t)),(fun t=>P.ap (τ t)),
      (fun t=>P.am (τ t)),(fun t=>P.major (τ t)),(fun t=>P.major0 (τ t)),(fun t=>P.majorN (τ t)),
      L _ _ P.majorL,(fun t=>P.e (τ t)),(fun t=>P.b (τ t)),(fun t=>P.coef (τ t)),(fun t=>P.e0 (τ t)),
      L _ _ P.eL,(fun t=>P.b0 (τ t)),L _ _ P.bL,(fun t=>P.coef0 (τ t)),L _ _ P.coefL,(fun t=>P.budget (τ t)),
      (fun t=>P.ext (τ t)),(fun t=>P.axis (τ t)),P.weight,P.val,P.weight0,L _ _ P.weightL,(fun j=>L _ _ (P.valL j)),P.mass,P.Wval,P.Aval⟩

def simplex_covering_from_opposite_pair {m n : Nat}
    {W : Nat→Fin n→Fin (n+4)→R} {W0 : Fin n→Fin (n+4)→R}
    {Z : Nat→CentroidBlock m→Fin (n+4)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+4)→R} {τ : Nat→Nat}
    (P : PairCoveringCompactOnFour W W0 Z o good A s K S v τ)
    (r : R) (op : ∀ j,v (A 1) j= -(r*v (A 0) j)) :
    SimplexCompactCovering W W0 Z o good A s K S v τ := by
  refine ⟨P.r,P.p,P.loc,P.po,P.cover,P.h,P.α,P.ap,P.am,P.major,P.major0,P.majorN,P.majorL,
    P.e,P.b,P.coef,P.e0,P.eL,P.b0,P.bL,P.coef0,P.coefL,P.budget,P.ext,P.axis,
    P.weight,P.val,P.weight0,P.weightL,P.valL,P.mass,P.Wval,?_⟩
  intro i
  refine Fin.cases P.Aval (fun j=>?_) i
  have J : j.succ=(1:Fin 2) := Fin.ext (by change j.val+1=1;have h:=j.isLt;omega)
  rw [J,show v (A 1)=(fun j=>(-r)*v (A 0) j) by funext j;rw [op];grind only,
    dot_scale_left_real,P.Aval,AwgnFieldToolkit.mul_zero]

theorem covering_simplex_external_relative {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} (p : SimplexCompactCovering W W0 Z o good A s K S v τ)
    (D : CentroidBlock m) (dg : good D) (dd : ∀ i,D≠A i) :
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (p.α t)
    let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p.p i)) (p.h t) (U t)
    RelativeScoreTail (fun t=>dot (U t) (Z (τ t) D)) (fun t=>dot (P t) (Z (τ t) D)) K := by
  intro U P
  exact ⟨fun t=>(p.ext t D dg dd).1,p.e,fun _=>0,p.e0,fun _=>AwgnFieldToolkit.le_refl,p.eL,limit_const 0,
    fun t=>by rw [AwgnFieldToolkit.add_zero];exact (p.ext t D dg dd).2⟩

theorem covering_simplex_relative_cross {m n a b d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} (p : SimplexCompactCovering W W0 Z o good A s K S v τ)
    (q : SimplexCompactCovering W W0 Z o good B s K S v τ)
    (bg : ∀ i,good (B i)) (bd : ∀ i j,B i≠A j) (s0 : ∀ t,0≤s t) :
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (p.α t)
    let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p.p i)) (p.h t) (U t)
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (q.α t)
    let Q := fun t=>orthogonalResidual (fun i=>W (τ t) (q.p i)) (q.h t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
  intro U P V Q
  let Y := fun t i=>Z (τ t) (B i)
  let F := fun t i=>W (τ t) (q.p i)
  let c := fun t=>projectionCoefficients (F t) (q.h t) (V t)
  apply two_owner_external_cross_tail U P Y q.α (fun t i=>le_of_lt (q.ap t i)) q.am F c q.loc K S
    p.e (fun t=>s (τ t)) p.b q.coef p.e0 (fun t=>s0 _) p.b0 q.coef0 p.eL p.bL q.coefL
    (fun t i=>(p.ext t _ (bg i) (bd i)).1) (fun t i=>(p.ext t _ (bg i) (bd i)).2) ?_ q.budget
  intro t i
  have H := p.axis t (q.p i) (fun j=>by rw [q.po];exact bd _ j)
  rw [q.po] at H
  rw [dot_comm (P t) (F t i)]
  exact H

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
