import AWGNPhysicalMultipleOwnerRawReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 3400000 in
/-- The row contraction uses only the ordered-entry limits, not a single
common partition or scale on every pair of owners. -/
theorem physical_parametric_owner_raw_receiver {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (s : Nat→R) (θ N : Nat→Fin a→R)
    (K H Q G S M B : R) (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (S0 : 0≤S) (M0 : 0≤M) (B0 : 0≤B)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (tp : ∀ t i,0<θ t i) (tm : ∀ t,finSum (θ t)=1)
    (N0 : ∀ t i,0≤N t i) (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (Nw : Nat→Fin n→R) (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j l m,o i=some l→o j=some m→l≠m→
      realAbs (axisDefect (W t) i j)≤G*(s t*s t)*(K-dot (Z t l) (Z t m)))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→u≠i→
      realAbs (dot (W t j) (Z t i))≤S*s t*(K-dot (Z t u) (Z t i)))
    (entry : ∀ i j (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i*N t j)→
      (i≠j→∀ t,realAbs (E t)≤C*(s t*s t)*(K-dot (Z t i) (Z t j)))→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0)
    (toFree : ∀ i (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i)→
      RealConverges (fun t=>realAbs (E t)/(θ t i/s t)) 0)
    (crossCap : ∀ t i j,i≠j→dot (Z t i) (Z t j)≤K)
    (cap : ∀ t i,dot (Z t i) (F t)≤K)
    (ext : ∀ t i j,o i=some j→realAbs (dot (W t i) (F t))≤S*s t*(K-dot (Z t j) (F t)))
    (bd : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B)
    (bal : ∀ t,orthogonalResidual (W t) (hw t) (coordinates (Z t) (θ t))=(fun _=>0)) :
    RealConverges (fun t=>dot (coordinates (Z t) (θ t)) (F t)) 0 := by
  let ρ := fun t i=>match o i with | some j=>θ t j/s t | none=>1
  have t1 t i : θ t i≤1 := by
    have E := nonnegative_finSum_term_le (θ t) (fun j=>le_of_lt (tp t j)) i
    rwa [tm] at E
  have Gm i j : RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0 := by
    have divOne : ∀ a:R,a/1=a := by intro a;grind only
    cases I:o i <;> cases J:o j
    · have sq := limit_mul _ _ _ _ sL sL
      rw [AwgnFieldToolkit.zero_mul] at sq
      have lim := dual_scale_const_limit _ (H*M*M) sq
      simp only [ρ,I,J,Lean.Grind.Semiring.mul_one,divOne]
      apply scaled_bound_limit_zero _ _ lim (fun _=>(realAbs_bounds _).1)
      intro t
      have c := mul_nonneg H0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))
      have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (free t i I) c) (Nw0 t j)
      have g := mul_le_mul_of_nonneg_left (free t j J) (mul_nonneg c M0)
      exact le_trans (coarse t i j) (le_trans f (le_trans g (by grind only)))
    · rename_i v
      have E := scaled_free_to_home_entries_vanish s (fun t=>θ t v) (fun t=>Nw t i) (fun t=>N t v)
        (fun t=>axisDefect (W t) i j) H M sp (fun t=>le_of_lt (tp t v)) (fun t=>t1 t v)
        (fun t=>Nw0 t i) (fun t=>N0 t v) H0 (fun t=>free t i I)
        (fun t=>by have E:=coarse t i j;rwa [owned t j v J] at E) (shr v)
      simpa only [ρ,I,J,divOne] using E
    · rename_i u
      have E := toFree u (fun t=>axisDefect (W t) i j) (H*M) (mul_nonneg H0 M0)
        (fun t=>by
          have E := coarse t i j
          rw [owned t i u I] at E
          have P := mul_le_mul_of_nonneg_left (free t j J)
            (mul_nonneg (mul_nonneg H0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))) (N0 t u))
          exact le_trans E (le_trans P (by grind only)))
      simpa only [ρ,I,J,Lean.Grind.Semiring.mul_one] using E
    · rename_i u v
      have E := entry u v (fun t=>axisDefect (W t) i j) (H+G) (by grind only)
        (fun t=>by
          have h := coarse t i j
          rw [owned t i u I,owned t j v J] at h
          have P := mul_le_mul_of_nonneg_right (show H≤H+G by grind only)
            (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (N0 t u)) (N0 t v))
          exact le_trans h (by grind only))
        (fun ne t=>by
          have gap0 : 0≤K-dot (Z t u) (Z t v) := by have E:=crossCap t u v ne;grind only
          have P := mul_le_mul_of_nonneg_right (show G≤H+G by grind only)
            (mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) gap0)
          exact le_trans (sharp t i j u v I J ne) (by grind only))
      simpa only [ρ,I,J] using E
  have Fc i j : RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0 := by
    cases J:o j with
    | none =>
      have L := dual_scale_const_limit _ (Q*M) (shr i)
      simp only [ρ,J,show ∀ a:R,a/1=a by intro a;grind only]
      apply scaled_bound_limit_zero _ _ L (fun t=>mul_nonneg (realAbs_bounds _).1 (le_of_lt (tp t i)))
      intro t
      have H := force t i j
      have T := mul_le_mul_of_nonneg_left (free t j J)
        (mul_nonneg (mul_nonneg Q0 (le_of_lt (sp t))) (N0 t i))
      have U := mul_le_mul_of_nonneg_left (t1 t i) (realAbs_bounds (dot (W t j) (Z t i))).1
      grind only
    | some u =>
      let E := fun t=>s t*dot (W t j) (Z t i)
      have eabs t : realAbs (E t)=s t*realAbs (dot (W t j) (Z t i)) :=
        site_abs_mul_nonnegative _ _ (le_of_lt (sp t))
      have E0 := entry u i E (Q+S) (by grind only)
        (fun t=>by
          rw [eabs]
          have h := force t i j
          rw [owned t j u J] at h
          have U := mul_le_mul_of_nonneg_left h (le_of_lt (sp t))
          have V := mul_le_mul_of_nonneg_right (show Q≤Q+S by grind only)
            (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (N0 t u)) (N0 t i))
          grind only)
        (fun ne t=>by
          have gap0 : 0≤K-dot (Z t u) (Z t i) := by have E:=crossCap t u i ne;grind only
          rw [eabs]
          have U := mul_le_mul_of_nonneg_left (forceSharp t i j u J ne) (le_of_lt (sp t))
          have V := mul_le_mul_of_nonneg_right (show S≤Q+S by grind only)
            (mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) gap0)
          grind only)
      have E1 : (fun t=>realAbs (E t)*(θ t i/s t)/(θ t u/s t))=
          (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) := by
        funext t
        rw [eabs]
        have H := AwgnFieldToolkit.div_mul_cancel (a:=θ t i) (show s t≠0 by have F:=sp t;grind only)
        dsimp [ρ]
        rw [J]
        grind only
      rwa [E1] at E0
  exact scaled_centroid_raw_receiver_from_entry_limits W hw Z F θ s o K S B sp tp tm S0 B0 cap ext bd Gm Fc bal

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
