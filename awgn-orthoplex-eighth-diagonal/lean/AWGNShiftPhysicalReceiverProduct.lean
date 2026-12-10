import AWGNPhysicalASFiniteOuterProducts

namespace AwgnCompletion
local notation "R" => RatCompletion

noncomputable def zeroPadPhysicalTail (J : Nat) (X : Nat→R) (t : Nat) : R :=
  if J≤t then X (t-J) else 0

theorem zeroPadPhysicalTail_cancel (J : Nat) (X : Nat→R) (t : Nat) :
    zeroPadPhysicalTail J X (t+J)=X t := by
  unfold zeroPadPhysicalTail
  simp only [show J≤t+J by omega,↓reduceIte,Nat.add_sub_cancel]

theorem zeroPadPhysicalTail_limit (J : Nat) (X : Nat→R) (L : R)
    (h : RealConverges X L) : RealConverges (zeroPadPhysicalTail J X) L := by
  intro ε ep
  obtain ⟨N,H⟩ := h ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have Jt : J≤t := by omega
  simpa only [zeroPadPhysicalTail,Jt,↓reduceIte] using H (t-J) (by omega)

theorem physical_receiver_product_tail_lift
    (P s : Nat→R)
    (complete : ∀ c b : Nat→R,∀ bLim : R,
      (∀ t,0≤b t)→RealConverges b bLim→(∀ t,realAbs (c t)≤s t*b t)→
        RealConverges (fun t=>P t*c t) 0) :
    ∀ J,∀ c b : Nat→R,∀ bLim : R,
      (∀ t,0≤b t)→RealConverges b bLim→(∀ t,realAbs (c t)≤s (t+J)*b t)→
        RealConverges (fun t=>P (t+J)*c t) 0 := by
  intro J c b bLim b0 bl cap
  let C := zeroPadPhysicalTail J c
  let B := zeroPadPhysicalTail J b
  have B0 t : 0≤B t := by
    unfold B zeroPadPhysicalTail
    split
    · exact b0 _
    · exact AwgnFieldToolkit.le_refl
  have Bcap t : realAbs (C t)≤s t*B t := by
    by_cases h : J≤t
    · simp only [C,B,zeroPadPhysicalTail,h,↓reduceIte]
      have F := cap (t-J)
      rwa [Nat.sub_add_cancel h] at F
    · have z : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
      simp only [C,B,zeroPadPhysicalTail,h,↓reduceIte,z,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.le_refl]
  have T := complete C B bLim B0 (zeroPadPhysicalTail_limit J b bLim bl) Bcap
  have E := convergence_after_common_tail _ _ T J
  simpa only [C,zeroPadPhysicalTail_cancel] using E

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
