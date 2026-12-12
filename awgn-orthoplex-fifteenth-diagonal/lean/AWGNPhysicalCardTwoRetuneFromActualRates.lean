import AWGNPhysicalPairedRetuneFromActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 15500000 in
theorem multistage_card_two_exact_retune_from_actual_rates {m n a h d b : Nat}
    (hb : b=2) (one : Fin b) (oneval : one.val=1)
    (W : Nat→Fin n→Fin d→R)
    (E : Fin h→Fin d→R) (q v : Fin d→R)
    (EInd : CoordinateIndependent E) (qp : 0<dot q q) (vp : 0<dot v v) (qv : dot q v=0)
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (s κ g u I : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (β : Nat→Fin b→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C)
    (c L : R) (cp : 0<c) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let RA := fun t i=>orthogonalResidual (W t) (hw t) (AA t i)
    let RB := fun t i=>orthogonalResidual (W t) (hw t) (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j)) →
    (∀ j,RealConverges (fun t=>I t*RB t one j) (v j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (-(c*q j))) →
    RealConverges (fun t=>κ t*u t*(K-dot (coordinates (AA t) (α t)) (coordinates (BB t) (β t)))) L →
    RealConverges (fun t=>I t/(u t*β t one)) 0 →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (BB t) K i j*β t j/β t i) 0) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      let U := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (Fin.addCases A B j)) (θ t))
      (∀ t i,dot (E i) (U t)=0) ∧ (∀ t,dot q (U t)=0) ∧ (∀ t,dot v (U t)=0) := by
  subst b
  have eq : one=(1:Fin 2) := Fin.ext oneval
  subst one
  exact multistage_paired_exact_retune_from_actual_rates W E q v EInd qp vp qv Eq Ev Z o good A B sg dist
    s κ g u I K H Q S G fr gp κp up Ip gap α D β ap am bp bm room c L cp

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
