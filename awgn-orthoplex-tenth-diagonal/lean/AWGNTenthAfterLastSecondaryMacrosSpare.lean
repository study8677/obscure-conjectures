import AWGNTenthSecondaryMacrosSpareTerminal
import AWGNTenthAfterLastSecondarySupportRoutes


namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent coordinates)

def LowOneGuardInitialActivation.secondOpposedAgainstSpare {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {B : TenthLowFamilyLabels (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrame (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+5)→R}
    (H : LowOneGuardInitialActivation B i j d P y) (l : Fin B.b) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (Ω : R) (x : Fin (n+5)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      Ω+coordSize x=1 ∧ RealConverges w Ω ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∀ a,dot (P.W0 a) x=0) ∧ (∀ a,dot (B.activatesOneProbes i d a) x=0) ∧
      (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) x=0) ∧
      (∀ D,D∈base→(∀ u,D≠B.activatesOneSites i d u)→ω D=0→dot (v D) x≤0) ∧
      let q := (P.cov j).pk.val
      let e := v (B.D l)
      (Ω=0 ∧ ∃ c:R,0<c ∧ ∀ j,x j+c*e j=0) ∨
      ((P.cov j).pk.weight=0 ∧ ∃ c:R,0<c ∧ ∀ j,q j+c*e j=0)

set_option maxHeartbeats 13500000 in
theorem tenth_diagonal_reduce_after_last_secondary_macros_spare {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((r+2)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((r+r)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ {h f : Nat}, (4≤h) → (h≤6) → (f+h-5=r-2) →
      ∀ (ω : CentroidBlock (r+r+6)→R) (v : CentroidBlock (r+r+6)→Fin (r+8)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabels (n:=r+3) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrame (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P →
        B.q=2 → B.b=2 →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∀ (i j : Fin B.q) (d e : Fin B.b),i≠j → d≠e →
          (P.cov i).pk.weight=0 → ∀ c : R,0<c →
          (∀ u,(P.cov i).pk.val u+c*v (B.D d) u=0) →
          ∀ H : LowOneGuardInitialActivation B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
          H.secondOpposedAgainstSpare e →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply tenth_diagonal_reduce_after_last_secondary_support_routes hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs h f hl hi key ω v σ ss B P dep q2 b2 yl
    i j d e ij de iz c cp re H dep'
  obtain ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,br⟩ := dep'
  rcases br with both|spare
  · have data : H.secondOpposedMacros := ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,both⟩
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    have result := H.secondary_macros_with_spare_terminal q2 b2 hi ij e de c cp re data hk sp yl
    let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
    have α0 j : 0≤α j := by dsimp [α];split <;> grind only
    have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
    obtain ⟨τ,_,lower⟩ := one_macro_terminal_tangent_energy C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A i) B.F (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
      φ hφ0 hφ1 result
    exact ⟨τ,by simpa only [key] using lower⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs hl hi key ω v σ ss B P dep q2 b2 yl
      i j d e ij de iz c cp re H ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,spare⟩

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
