import AWGNNestedSharpEntryPair
import AWGNPhysicalVirtualOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 4000000 in
theorem nested_mixed_physical_entries {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→Fin a→Fin d→R)
    (o : Fin n→Option (Fin a)) (s : Nat→R) (θ N : Nat→Fin a→R) (Nw : Nat→Fin n→R)
    (H Q G S B K : R) (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (S0 : 0≤S) (B0 : 0≤B)
    (sp : ∀ t,0<s t) (tp : ∀ t i,0<θ t i) (mass : ∀ t,finSum (θ t)=1)
    (n0 : ∀ t i,0≤N t i) (nw0 : ∀ t i,0≤Nw t i)
    (own : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤B)
    (gc : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (xc : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (gs : ∀ t i j u v,o i=some u→o j=some v→u≠v→
      realAbs (axisDefect (W t) i j)≤G*(s t*s t)*(K-dot (Z t u) (Z t v)))
    (xs : ∀ t i j u,o j=some u→u≠i→
      realAbs (dot (W t j) (Z t i))≤S*s t*(K-dot (Z t u) (Z t i)))
    (ss : RealConverges s 0) (sh : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (leave : ∀ (j : Fin a) (E : Nat→R) (J : R),0≤J→(∀ t,realAbs (E t)≤J*(s t*s t)*N t j)→
      RealConverges (fun t=>realAbs (E t)/(θ t j/s t)) 0)
    (ownedKernel : ∀ (i j : Fin a) (E : Nat→R) (H G : R),0≤H→0≤G→(∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j)→
      (i≠j→∀ t,realAbs (E t)≤G*(s t*s t)*(K-dot (Z t i) (Z t j)))→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0) :
    let ρ := mixedOwnerRadius o s θ
    (∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0) ∧
    (∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0) := by
  intro ρ
  have one t j : θ t j≤1 := by
    rw [←mass t]
    exact nonnegative_finSum_term_le (θ t) (fun i=>le_of_lt (tp t i)) j
  have simp1 (x : R) : x/1=x := by grind only
  refine ⟨?_,?_⟩
  · intro i j
    cases I:o i <;> cases J:o j
    · have L := limit_mul _ _ _ _ ss ss
      rw [AwgnFieldToolkit.zero_mul] at L
      have T := dual_scale_const_limit _ (H*B*B) L
      simp only [ρ,mixedOwnerRadius,I,J,Lean.Grind.Semiring.mul_one,simp1]
      apply scaled_bound_limit_zero _ _ T (fun t=>(realAbs_bounds _).1)
      intro t
      have a := gc t i j
      have u := mul_nonneg H0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))
      have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (free t i I) u) (nw0 t j)
      have e := mul_le_mul_of_nonneg_left (free t j J) (mul_nonneg u B0)
      grind only
    · rename_i v
      have T := scaled_free_to_home_entries_vanish s (fun t=>θ t v) (fun t=>Nw t i)
        (fun t=>N t v) (fun t=>axisDefect (W t) i j) H B sp
        (fun t=>le_of_lt (tp t v)) (fun t=>one t v) (fun t=>nw0 t i) (fun t=>n0 t v) H0
        (fun t=>free t i I) (fun t=>by have A:=gc t i j;rwa [own t j v J] at A) (sh v)
      simpa only [ρ,mixedOwnerRadius,I,J,simp1] using T
    · rename_i u
      have T := leave u (fun t=>axisDefect (W t) i j) (H*B) (mul_nonneg H0 B0) (fun t=>by
        have h := gc t i j
        rw [own t i u I] at h
        have p := mul_nonneg (mul_nonneg H0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))) (n0 t u)
        have q := mul_le_mul_of_nonneg_left (free t j J) p
        grind only)
      simpa only [ρ,mixedOwnerRadius,I,J,Lean.Grind.Semiring.mul_one] using T
    · rename_i u v
      have T := ownedKernel u v (fun t=>axisDefect (W t) i j) H G H0 G0
        (fun t=>by have A:=gc t i j;rwa [own t i u I, own t j v J] at A)
        (fun ne t=>gs t i j u v I J ne)
      simpa only [ρ,mixedOwnerRadius,I,J] using T
  · intro i j
    cases J:o j with
    | none =>
      have lim := dual_scale_const_limit _ (Q*B) (sh i)
      simp only [ρ,mixedOwnerRadius,J,simp1]
      apply scaled_bound_limit_zero _ _ lim
        (fun t=>mul_nonneg (realAbs_bounds _).1 (le_of_lt (tp t i)))
      intro t
      have c := xc t i j
      have qq := mul_nonneg (mul_nonneg Q0 (le_of_lt (sp t))) (n0 t i)
      have d := mul_le_mul_of_nonneg_left (free t j J) qq
      have P : realAbs (dot (W t j) (Z t i))≤Q*B*(s t*N t i) := by grind only
      have Q := mul_le_mul_of_nonneg_right (one t i) (realAbs_bounds (dot (W t j) (Z t i))).1
      grind only
    | some u =>
      have T := ownedKernel u i (fun t=>s t*dot (W t j) (Z t i)) Q S Q0 S0
        (fun t=>by
          rw [site_abs_mul_nonnegative _ _ (le_of_lt (sp t))]
          have H := xc t i j
          rw [own t j u J] at H
          have Q := mul_le_mul_of_nonneg_left H (le_of_lt (sp t))
          grind only)
        (fun ne t=>by
          rw [site_abs_mul_nonnegative _ _ (le_of_lt (sp t))]
          have H := mul_le_mul_of_nonneg_left (xs t i j u J ne) (le_of_lt (sp t))
          grind only)
      simpa only [ρ,mixedOwnerRadius,J] using
        nested_owned_source_reduce_gram s (fun t=>θ t u) (fun t=>θ t i) (fun t=>dot (W t j) (Z t i)) sp T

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
