import AWGNSeventhRegularTripleClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates countSites gathered CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

set_option maxHeartbeats 3900000 in
theorem lower_after_deleting_regular_labels {m p n d : Nat}
    (V : Fin m→Fin (p+d)→R) (X : Nat→Fin m→Fin (p+d)→R) (T : Nat→R) (K L : R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1) (vu : ∀ i,dot (V i) (V i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (τ : Fin p→Fin m) (ι : Fin n→Fin m)
    (τi : ∀ i j,τ i=τ j→i=j) (ιi : ∀ i j,ι i=ι j→i=j)
    (sep : ∀ i j,τ i≠ι j) (io : CoordinateIndependent (fun i=>V (τ i)))
    (vo : ∀ i j,i≠j→dot (V (τ i)) (V (τ j))≤0)
    (ort : ∀ i j,dot (V (τ i)) (V (ι j))=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (lower : ∀ (Y : Nat→Fin n→Fin d→R) (U : Nat→R) (K : R),
      DivergesPositively U → (∀ t,0<U t) → 0≤K →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      ∀ (ψ : R→R),(∀ u,0≤ψ u)→(∀ u,1+u≤ψ u)→
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→L-ε≤orderedTangentEnergy ψ (U t*U t) (Y t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→L-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro ε ep
  let s := fun t=>T t*T t
  let d : R := (n:Nat)
  let e := ε/(4*(d*d*(K+1)+ε+1))
  have dp : 0≤d := nat_real_nonnegative _
  have kp : 0≤d*d*(K+1) := mul_nonneg (mul_nonneg dp dp) (by grind only)
  have p0 : 0<4*(d*d*(K+1)+ε+1) := by grind only
  have epos : 0<e := by unfold e;exact (dual_positive_quantities_nonzero _ _ ep p0).2.2.2
  have ex := AwgnFieldToolkit.div_mul_cancel (a:=ε) (show 4*(d*d*(K+1)+ε+1)≠0 by grind only)
  have ee : e*(4*(d*d*(K+1)+ε+1))=ε := ex
  have es : e≤1/2 := by
    by_cases h : e≤1/2
    · exact h
    · have P := mul_pos (show 0<e-1/2 by grind only) p0
      have Q := mul_nonneg (show 0≤(2:R) by grind only) kp
      grind only
  let Err := 2*(K+1)*e
  have Err0 : 0≤Err := mul_nonneg (by grind only) (le_of_lt epos)
  have budget : d*d*Err≤ε/2 := by
    have h := mul_nonneg (le_of_lt epos) (show 0≤ε+1 by grind only)
    dsimp [Err]
    grind only
  obtain ⟨N,H⟩ := remove_independent_regular_frame X V hX hu vu τ ι τi ιi sep io vo ort
    s (fun t=>mul_pos (ht t) (ht t)) K hk (fun t i j ne=>cap t i j ne) e epos es
  have Yx t := H (t+N) (by omega)
  let Y := fun t=>Classical.choose (Yx t)
  have Yh t := Classical.choose_spec (Yx t)
  have sc t i j (ne : i≠j) : (T (t+N)*T (t+N))*dot (Y t i) (Y t j)≤K+Err := by
    have hz := (Yh t).2 i j ne
    have hb := cap (t+N) _ _ (fun eq=>ne (ιi _ _ eq))
    change s (t+N)*dot (Y t i) (Y t j)≤s (t+N)*dot (X (t+N) (ι i)) (X (t+N) (ι j))+Err at hz
    dsimp [s] at hz
    grind only
  obtain ⟨J,Jh⟩ := lower Y (fun t=>T (t+N)) (K+Err)
    (divergence_after_common_tail _ hT N) (fun t=>ht _)
    (by grind only) (fun t=>(Yh t).1) sc singletonTangentClip singleton_clip_nonneg singleton_clip_tangent
    (ε/2) (by grind only)
  refine ⟨J+N,fun t late=>?_⟩
  have H1 := Jh (t-N) (by omega)
  have TN : (t-N)+N=t := by omega
  rw [TN] at H1
  have H2 := injective_restriction_clip_energy (X t) (Y (t-N)) ι ιi (T t*T t) Err Err0 φ hφ0 hφ1 (fun i j ne=>by
    have h := (Yh (t-N)).2 i j ne
    change s (t-N+N)*dot (Y (t-N) i) (Y (t-N) j)≤s (t-N+N)*dot (X (t-N+N) (ι i)) (X (t-N+N) (ι j))+Err at h
    dsimp [s] at h
    rw [TN] at h
    exact h)
  dsimp [d] at budget
  grind only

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
