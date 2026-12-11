import AWGNPhysicalPairRegularCoveringPacketUniversalResidual
import AWGNFiniteSubsequenceSynchronization
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure PairCoveringCompactOnUniversalResidual {m n zdim : Nat}
    (W : Nat→Fin n→Fin (n+zdim)→R) (W0 : Fin n→Fin (n+zdim)→R)
    (Z : Nat→CentroidBlock m→Fin (n+zdim)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (s : Nat→R) (K S : R) (v : CentroidBlock m→Fin (n+zdim)→R)
    (τ : Nat→Nat) where
  r : Nat
  p : Fin r→Fin n
  loc : Fin r→Fin 2
  po : ∀ i,o (p i)=A (loc i)
  cover : ∀ i,(∃ j,o i=A j)→∃ q,p q=i
  h : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i))
  α : Nat→Fin 2→R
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
  side : Nat→Fin (n+zdim)→R
  sideOrth : ∀ t,dot (side t) (orthogonalResidual (fun i=>W (τ t) (p i)) (h t)
    (coordinates (fun i=>Z (τ t) (A i)) (α t)))=0
  sideL : ∀ j,RealConverges (fun t=>side t j) (v (A 0) j)
  weight : R
  val : Fin (n+zdim)→R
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
  Aval : dot (v (A 0)) val=0

set_option maxHeartbeats 5900000 in
theorem physical_synchronous_covering_compact_pairs_universalResidual {m n k zdim : Nat}
    (W : Nat→Fin n→Fin (n+zdim)→R) (W0 : Fin n→Fin (n+zdim)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+zdim)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin k→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (s : Nat→R) (K H Q S G : R) (Qp : 0<Q) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+zdim)→R)
    (az : ∀ i j,ω (A i j)=0) (opp : ∀ i,dot (v (A i 1)) (v (A i 0))<0)
    (mass : ∀ D,good D→ω D+coordSize (v D)=1) :
    let w := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>w t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∀ i,Nonempty (PairCoveringCompactOnUniversalResidual W W0 Z o good (A i) s K S v τ) := by
  intro w wl vl
  obtain ⟨shr,s0,H0,_,S0,G0,og,hw,_,_,_,gc,xc,sm,gs,xs,cap⟩ := fr
  apply finite_synchronous_strict_subsequence
    (fun i τ=>Nonempty (PairCoveringCompactOnUniversalResidual W W0 Z o good (A i) s K S v τ))
  · intro i σ ss
    let L := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h σ ss
    obtain ⟨τ,ts,r,p,loc,po,co,hi,α,_,am,LA,la,ap,major,shrA,e,b,c,e0,eL,b0,bL,c0,cL,
      coef,ext,axis,Rm,orth,rL,weight,val,weight0,weightL,valL,cm,Wv,Av⟩ :=
      physical_single_pair_regular_covering_packet_universalResidual (fun t=>W (σ t)) W0 (fun t=>hw _) (fun i j=>L _ _ (WL i j))
        o (A i) (fun t=>Z (σ t)) good og (ag i) (fun t=>s (σ t)) K H Q S G
        (fun t=>s0 _) H0 Qp S0 G0 (fun t=>w (σ t)) ω v (fun _ _=>le_of_lt (compact_weight_positive _ _))
        (fun D dg=>L _ _ (wl D dg)) (fun D dg j=>L _ _ (vl D dg j)) mass (az i) (opp i)
        (fun D dg=>L _ _ (shr D dg)) (fun t=>gc _) (fun t=>xc _) (fun t=>sm _) (fun t=>gs _) (fun t=>xs _) (fun t=>cap _)
    exact ⟨τ,ts,⟨⟨r,p,loc,po,co,hi,α,ap,am,LA,la,major,shrA,e,b,c,e0,eL,b0,bL,c0,cL,coef,ext,
      axis,Rm,orth,rL,weight,val,weight0,weightL,valL,cm,Wv,Av⟩⟩⟩
  · intro i σ τ ts H
    obtain ⟨Pkt⟩ := H
    let L := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h τ ts
    exact ⟨⟨Pkt.r,Pkt.p,Pkt.loc,Pkt.po,Pkt.cover,(fun t=>Pkt.h (τ t)),(fun t=>Pkt.α (τ t)),(fun t=>Pkt.ap (τ t)),
      (fun t=>Pkt.am (τ t)),(fun t=>Pkt.major (τ t)),(fun t=>Pkt.major0 (τ t)),(fun t=>Pkt.majorN (τ t)),
      L _ _ Pkt.majorL,(fun t=>Pkt.e (τ t)),(fun t=>Pkt.b (τ t)),(fun t=>Pkt.coef (τ t)),(fun t=>Pkt.e0 (τ t)),
      L _ _ Pkt.eL,(fun t=>Pkt.b0 (τ t)),L _ _ Pkt.bL,(fun t=>Pkt.coef0 (τ t)),L _ _ Pkt.coefL,(fun t=>Pkt.budget (τ t)),
      (fun t=>Pkt.ext (τ t)),(fun t=>Pkt.axis (τ t)),(fun t=>Pkt.side (τ t)),(fun t=>Pkt.sideOrth (τ t)),(fun j=>L _ _ (Pkt.sideL j)),
      Pkt.weight,Pkt.val,Pkt.weight0,L _ _ Pkt.weightL,(fun j=>L _ _ (Pkt.valL j)),Pkt.mass,Pkt.Wval,Pkt.Aval⟩⟩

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
