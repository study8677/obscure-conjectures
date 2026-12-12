import AWGNPhysicalDualReceiverUnordered

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def PhysicalDualReceiverEngine : Prop :=
  ∀ {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (C : CentroidBlock m)
    (good : CentroidBlock m→Prop) (_og : ∀ i,good (o i)) (_ag : ∀ i,good (A i)) (_bg : ∀ i,good (B i)) (_cg : good C)
    (_ab : ∀ i j,A i≠B j) (_ac : ∀ i,A i≠C) (_bc : ∀ j,B j≠C)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu LA LB : Nat→R)
    (K S H Q G F M q g0 : R)
    (_S0 : 0≤S) (_Hp : 0<H) (_Q0 : 0≤Q) (_G0 : 0≤G) (_Fp : 0<F) (_M0 : 0≤M) (_qp : 0<q) (_gp : 0<g0)
    (_sp : ∀ t,0<s t) (_wp : ∀ t,0<w t) (_up : ∀ t,0<u t)
    (_lp : ∀ t,0<lam t) (_mp : ∀ t,0<mu t) (_one : ∀ t,lam t+mu t=1)
    (_lap : ∀ t,0<LA t) (_lbp : ∀ t,0<LB t)
    (_αp : ∀ t i,0<α t i) (_βp : ∀ t i,0<β t i)
    (_αm : ∀ t,finSum (α t)=1) (_βm : ∀ t,finSum (β t)=1)
    (_θ0 : ∀ t i,0≤θ t i) (_γ0 : ∀ t i,0≤γ t i)
    (_sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (_domA : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*lam t*α t i)
    (_domB : ∀ t i,mu t*β t i≤2*γ t i ∧ γ t i≤2*mu t*β t i)
    (_sL : RealConverges s 0) (_wL : RealConverges w 0) (_uL : RealConverges u 0)
    (_atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (_btL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (_rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) q),
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let U := fun t=>Z t C
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun i=>β t i*N t (B i))
    RealConverges (fun t=>w t*u t*D t) g0 →
    (∀ j,good j→RealConverges (fun t=>s t*N t j) 0) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    RealConverges (fun t=>1/(w t*PA t)) 0 →
    RealConverges (fun t=>1/(u t*PB t)) 0 →
    (∀ t i,N t (A i)≤LA t*α t i) → (∀ t i,N t (B i)≤LB t*β t i) →
    (∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→N t (o i)≤F) → (∀ t,N t C≤F) →
    (∀ t i,realAbs (dot (U t) (W t i))≤M) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t j,good j→∀ i,realAbs (dot (Z t j) (W t i))≤(Q*s t)*N t j*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i j,good j→o i≠j→realAbs (dot (W t i) (Z t j))≤(S*s t)*(K-dot (Z t (o i)) (Z t j))) →
    (∀ t i j,good i→good j→i≠j→dot (Z t i) (Z t j)≤K) →
    (∀ t,orthogonalResidual (W t) (hW t)
      (fun j=>coordinates (X t) (θ t) j+coordinates (Y t) (γ t) j)=(fun _=>0)) →
    RealConverges (fun t=>dot (coordinates (X t) (θ t)) (U t)+dot (coordinates (Y t) (γ t)) (U t)) 0

theorem physical_dual_receiver_engine_certified : PhysicalDualReceiverEngine :=
  @physical_dual_balanced_receiver_limit_unordered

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
