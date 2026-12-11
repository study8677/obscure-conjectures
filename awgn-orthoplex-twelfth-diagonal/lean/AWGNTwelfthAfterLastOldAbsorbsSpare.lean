import AWGNTenthAfterLastOldAbsorbsSpare
import AWGNTwelfthAfterLastSecondaryMacrosSpare

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent coordinates)



set_option maxHeartbeats 13500000 in
theorem twelfth_diagonal_reduce_after_last_old_absorbs_spare {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining6 : TwelfthRemainingSix r K φ)
    (remaining : ∀ (V : Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)→Fin (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((((r+2)+1)+1)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((((r+r)+1)+1)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      ∀ {h f : Nat}, (4≤h) → (h≤6) → (f+h-5=r-2) →
      ∀ (ω : CentroidBlock (r+r+8)→R) (v : CentroidBlock (r+r+8)→Fin (r+10)→R)
        (σ : Nat→Nat), AwgnBisection.StrictSteps σ →
        ∀ (B : TenthLowFamilyLabels (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : TenthVariableSimplexFrame (fun D=>D∈centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t))
            (fun t=>(1:R)/U (σ t)) K B.A ω v B.l), B.dependent P →
        B.q=2 → B.b=2 →
        (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
        ∀ (i j : Fin B.q) (d e : Fin B.b),i≠j → d≠e →
          (P.cov i).pk.weight=0 → ∀ c : R,0<c →
          (∀ u,(P.cov i).pk.val u+c*v (B.D d) u=0) →
          ∀ _H : LowOneGuardInitialActivation B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
          (P.cov j).pk.weight=0 → ∀ b : R,0<b →
          (∀ u,(P.cov j).pk.val u+b*v (B.D e) u=0) →
        ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
          4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply twelfth_diagonal_reduce_after_last_secondary_macros_spare hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining6:=remaining6)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg h f hl hi key ω v σ ss B P dep q2 b2 yl
    i j d e ij de iz c cp re H dep'
  obtain ⟨κ,ks,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,br⟩ := dep'
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  let y := fun a b=>v (B.F a) b/ω (B.F a)
  rcases br with ⟨wz,b,bp,anti⟩|⟨jz,b,bp,anti⟩
  · have xMv : coordSize x=1 := by rwa [wz,AwgnFieldToolkit.zero_add] at xM
    obtain ⟨J⟩ := H.old_absorbs_spare e de c cp re κ ks x D b bp anti xMv hk sp yl (wz ▸ wL) xL xG
    rcases J.after_double_activation_terminal_or_opposed q2 b2 hi ij sp yl with ⟨⟨term⟩⟩|pair
    · obtain ⟨τ,_,E⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
      exact ⟨τ,by simpa only [key] using E⟩
    · have result := J.double_activation_opposed_pair_terminal q2 b2 hi ij pair hk sp yl
      let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
      have α0 j : 0≤α j := by dsimp [α];split <;> grind only
      have α1 : finSum α=1 := by unfold α;rw [AwgnFieldProjection.finSum_single (fun _=>1)]
      obtain ⟨τ,_,lower⟩ := one_macro_terminal_tangent_energy C full reg ho
        (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
        (B.A i) B.F (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (fun _=>α) (fun _=>α0) (fun _=>α1)
        φ hφ0 hφ1 result
      exact ⟨τ,by simpa only [key] using lower⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg hl hi key ω v σ ss B P dep q2 b2 yl
      i j d e ij de iz c cp re H jz b bp anti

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
