import AWGNPhysicalThreeSpanningClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec codeGram codeGram_kernel_iff CoordinateIndependent)

theorem eventual_axis_independence_of_canonical_limit {m g : Nat}
    (A : Nat→Fin m→Fin (m+g)→R)
    (ha : ∀ i j,RealConverges (fun t=>A t i j) (basisVec (Fin.castAdd g i) j)) :
    ∃ N,∀ t,N≤t→CoordinateIndependent (A t) := by
  have eyeLim i j : RealConverges (fun t=>codeGram (A t) i j) (eye m i j) := by
    have E : dot (basisVec (Fin.castAdd g i):Fin (m+g)→R) (basisVec (Fin.castAdd g j))=eye m i j := by
      rw [basis_dot]
      have H : (Fin.castAdd g j : Fin (m+g))=Fin.castAdd g i ↔ j=i := by
        constructor
        · intro e; exact Fin.ext (congrArg (fun u : Fin (m+g)=>u.val) e)
        · intro e; rw [e]
      simp [basisVec,eye,H,eq_comm]
    have G := limit_dot _ _ _ _ (ha i) (ha j)
    rwa [E] at G
  obtain ⟨N,H⟩ := limit_invertibility_stable (fun t=>codeGram (A t)) (eye m) (eye m) eyeLim
    (fun v=>by rw [matVec_eye,matVec_eye])
  exact ⟨N,fun t ht v hv i=>H t ht v ((codeGram_kernel_iff _ _).mpr hv) i⟩

/-- No invertibility assumptions on the time sequence: the axis and head
Gram solves are available on a common sufficiently late tail. -/
theorem physical_three_spanning_from_rescaled_limits
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 3,ω (spanThreeIndex i)=0)
    (hfin : ∀ t r,w t (twoResidualIndex r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin 3,∃ j,v (spanThreeIndex i) j≠0)
    (p q u : R) (hp : 0<p) (hq : 0<q) (h_u : 0<u)
    (hdet : PlanarAux.perp (normalPoint (v (spanThreeIndex 0))) (normalPoint (v (spanThreeIndex 1)))≠0)
    (h₁ : p*(normalPoint (v (spanThreeIndex 0))).x+q*(normalPoint (v (spanThreeIndex 1))).x+
      u*(normalPoint (v (spanThreeIndex 2))).x=0)
    (h₂ : p*(normalPoint (v (spanThreeIndex 0))).y+q*(normalPoint (v (spanThreeIndex 1))).y+
      u*(normalPoint (v (spanThreeIndex 2))).y=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  obtain ⟨N,hN⟩ := eventual_axis_independence_of_canonical_limit (fun t=>physicalAxis (x t) (y t)) ha
  obtain ⟨J,hJ⟩ := normal_head_eventually_trivial (fun t=>physicalAxis (x t) (y t)) ha
  let M := N+J
  let τ := fun t=>t+M
  have low := physical_three_spanning_closed_from_limits (fun t=>x (τ t)) (fun t=>y (τ t))
    (fun t=>T (τ t)) K B (fun t=>w (τ t)) ω
    (divergence_after_common_tail T hT M) (fun t=>ht _) hk (fun t=>hw _)
    (fun i=>convergence_after_common_tail _ _ (hwL i) M) hh (fun t=>hfin _)
    (fun t=>hu _) (fun t=>cap _) v
    (fun i k=>convergence_after_common_tail _ _ (hraw i k) M)
    (fun i k=>convergence_after_common_tail _ _ (hv i k) M)
    (fun j k=>convergence_after_common_tail _ _ (ha j k) M)
    (fun t=>hN (τ t) (by dsimp [τ,M];omega))
    (fun t=>hJ (τ t) (by dsimp [τ,M];omega))
    hnz p q u hp hq h_u hdet h₁ h₂ φ hφ0 hφ1
  intro ε hε
  obtain ⟨K₀,H⟩ := low ε hε
  refine ⟨K₀+M,fun t ht=>?_⟩
  have P := H (t-M) (by omega)
  have eq : τ (t-M)=t := by dsimp [τ];omega
  rwa [eq] at P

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
