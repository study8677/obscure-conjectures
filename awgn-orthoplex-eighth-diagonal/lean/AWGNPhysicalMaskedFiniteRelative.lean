import AWGNScaledRowUnitOverride
import AWGNSingletonDeficitUnitBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 2300000 in
theorem physical_masked_virtual_owner_finite_relative {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F Y : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (live : Fin a→Bool) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : VirtualOwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M K C B : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤C*s t*D t (g u) (g i))
    (mass : ∀ t,finSum (fun i=>if live i then θ t i else 0)=1)
    (cap : ∀ t i,live i=true→dot (Z t i) (F t)≤K)
    (external : ∀ t i j,o i=some j→live j=true→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (bd : ∀ t i,realAbs (dot (W t i) (F t))≤B)
    (large : ∀ t i,live i=false→1≤θ t i/s t)
    (yc : ∀ t i,live i=true→dot (Z t i) (Y t)≤K)
    (yforce : ∀ t i j,o i=some j→live j=false→∀ l,live l=true→
      realAbs (dot (W t i) (Z t l))≤C*s t*(K-dot (Z t l) (Y t)))
    (ygram : ∀ t i j u v,o i=some u→o j=some v→live u=false→live v=true→
      realAbs (axisDefect (W t) i j)≤G*(s t*s t)*(K-dot (Z t v) (Y t)))
    (same : ∀ t i j u v,o i=some u→o j=some v→live u=false→live v=false→
      axisDefect (W t) i j=0)
    (ysmall : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (sGap : RealConverges (fun t=>s t*(K-dot (coordinates (fun i=>maskOwnerSource live (Z t) i) (θ t)) (Y t))) 0) :
    let U := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    RelativeScoreTail (fun t=>dot (U t) (F t))
      (fun t=>dot (orthogonalResidual (W t) (hw t) (U t))
        (orthogonalResidual (W t) (hw t) (F t))) K := by
  classical
  intro U
  let ρ := fun t i=>match o i with | some j=>θ t j/s t | none=>1
  let Z' := fun t=>maskOwnerSource live (Z t)
  have Z0 (x : Fin d→R) : realAbs (dot x (fun _=>0))=0 := by
    rw [AwgnFieldProjection.dot_zero_right]
    unfold realAbs;split <;> grind only
  have f0 t i j : realAbs (dot (W t j) (Z' t i))≤Q*s t*Nw t j*N t i := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0]
      exact mul_nonneg (mul_nonneg (mul_nonneg Q0 (le_of_lt (S.sp t))) (Nw0 t j)) (S.n0 t i)
    · simpa only [Z',maskOwnerSource,E,ite_true] using force t i j
  have fs t i j u (hj : o j=some u) (ne : g u≠g i) :
      realAbs (dot (W t j) (Z' t i))*(α t u*α t i)≤C*s t*D t (g u) (g i) := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0,
        AwgnFieldToolkit.zero_mul]
      exact mul_nonneg (mul_nonneg C0 (le_of_lt (S.sp t))) (S.g0 t u i ne)
    · simpa only [Z',maskOwnerSource,E,ite_true] using forceSharp t i j u hj ne
  let special := fun i=>match o i with | some j=> !(live j) | none=>false
  let owner := fun i=>if special i then none else o i
  have syes i (I : special i=true) : ∃ a,o i=some a ∧ live a=false := by
    cases J:o i with
    | none => simp only [special,J,Bool.false_eq_true] at I
    | some j =>
      refine ⟨j,rfl,?_⟩
      cases E:live j
      · rfl
      · simp only [special,J,E,Bool.not_true,Bool.false_eq_true] at I
  have snot i j (I : special i=false) (J : o i=some j) : live j=true := by
    cases E:live j
    · simp only [special,J,E,Bool.not_false,Bool.true_eq_false] at I
    · rfl
  have ov i j (I : owner i=some j) : o i=some j ∧ live j=true := by
    cases E:special i
    · have I' : o i=some j := by simpa only [owner,E,Bool.false_eq_true,ite_false] using I
      exact ⟨I',snot i j E I'⟩
    · simp only [owner,E,ite_true,reduceCtorEq] at I
  have large' t i (I : special i=true) : 1≤ρ t i := by
    obtain ⟨a,A,B⟩ := syes i I
    simpa only [ρ,A] using large t a B
  have pos t i : 0<ρ t i := by
    cases O:o i with
    | none => simp only [ρ,O];grind only
    | some j => simpa only [ρ,O] using (dual_positive_quantities_nonzero _ _ (S.tp t j) (S.sp t)).2.2.2
  let η := fun t i=>if live i then θ t i else (0:R)
  have Ueq t : U t=coordinates (Z' t) (η t) := by
    funext j
    unfold U coordinates
    congr 1
    funext i
    cases E:live i
    · simp only [Z',maskOwnerSource,η,E,Bool.false_eq_true,ite_false,AwgnFieldToolkit.mul_zero]
    · simp only [η,E,ite_true,Z']
  have η0 t i : 0≤η t i := by
    cases E:live i
    · simpa only [η,E,Bool.false_eq_true,ite_false] using (AwgnFieldToolkit.le_refl : (0:R)≤0)
    · simpa only [η,E,ite_true] using le_of_lt (S.tp t i)
  have capY t i : dot (Z' t i) (Y t)≤K := by
    cases E:live i
    · simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false,AwgnFieldProjection.dot_comm,
        AwgnFieldProjection.dot_zero_right]
      exact K0
    · simpa only [Z',maskOwnerSource,E,ite_true] using yc t i E
  have forceY r u (RO : o r=some u) (UL : live u=false) t i :
      realAbs (dot (W t r) (Z' t i))≤C*s t*(K-dot (Z' t i) (Y t)) := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0]
      rw [AwgnFieldProjection.dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right]
      exact mul_nonneg (mul_nonneg C0 (le_of_lt (S.sp t))) (by grind only)
    · simpa only [Z',maskOwnerSource,E,ite_true] using yforce t r u RO UL i E
  have real0 : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  have gap : RealConverges (fun t=>s t*(K-dot (coordinates (Z' t) (η t)) (Y t))) 0 := by
    simpa only [←Ueq] using sGap
  have sourceSmall r (Rr : special r=true) :
      RealConverges (fun t=>realAbs (dot (U t) (W t r))) 0 := by
    obtain ⟨jA,RA,AL⟩ := syes r Rr
    have vanish := (singleton_unit_axis_forcing_and_gram Z' Y (fun t=>W t r) η s K C 0
      S.sp η0 mass (by grind only) capY (forceY r jA RA AL) (fun _ _=>0)
      (fun t i=>by rw [real0];grind only) gap).1
    simpa only [Ueq] using vanish
  have rowSmall r j (Rr : special r=true) (Jj : special j=false) :
      RealConverges (fun t=>realAbs (axisDefect (W t) r j)*ρ t j) 0 := by
    obtain ⟨jA,RA,AL⟩ := syes r Rr
    cases e:o j with
    | none =>
      have T := limit_mul _ _ _ _ (ysmall jA) S.shrS
      rw [AwgnFieldToolkit.zero_mul] at T
      have U := dual_scale_const_limit _ (H*M) T
      simp only [ρ,e,Lean.Grind.Semiring.mul_one]
      apply scaled_bound_limit_zero _ _ U (fun t=>(realAbs_bounds _).1)
      intro t
      have H' := coarse t r j
      rw [owned t r jA RA] at H'
      have P := mul_le_mul_of_nonneg_left (free t j e)
        (mul_nonneg (mul_nonneg H0 (mul_nonneg (le_of_lt (S.sp t)) (le_of_lt (S.sp t)))) (S.n0 t jA))
      exact le_trans H' (le_trans P (by grind only))
    | some b =>
      have BL := snot j b Jj e
      let E := fun t (i : Fin a)=>if i=b then axisDefect (W t) r j else (0:R)
      have em t i : realAbs (E t i)≤G*(s t*s t)*(K-dot (Z' t i) (Y t)) := by
        by_cases ib:i=b
        · subst i
          simpa only [E,ite_true,Z',maskOwnerSource,BL] using ygram t r j jA b RA e AL BL
        · rw [show E t i=0 by simp only [E,ite_eq_right ib],real0]
          exact mul_nonneg (mul_nonneg G0 (mul_nonneg (le_of_lt (S.sp t)) (le_of_lt (S.sp t))))
            (by have H:=capY t i;grind only)
      have vanish := (singleton_unit_axis_forcing_and_gram Z' Y (fun t=>W t r) η s K C G
        S.sp η0 mass G0 capY (forceY r jA RA AL) E em gap).2 b
      simpa only [E,ite_true,η,BL,ρ,e] using vanish
  have sameSmall r j (Rr : special r=true) (Jj : special j=true) :
      RealConverges (fun t=>realAbs (axisDefect (W t) r j)) 0 := by
    obtain ⟨jA,RA,AL⟩ := syes r Rr
    obtain ⟨b,JB,BL⟩ := syes j Jj
    simpa only [fun t=>same t r j jA b RA JB AL BL,real0] using limit_const 0
  have load t := masked_virtual_owner_row_load (W t) (Z t) (F t) owner live (θ t) (s t) K C B
    (S.sp t) (S.tp t) K0 C0 B0 (mass t) (cap t)
    (fun i j I L=>external t i j (ov i j I).1 L)
    (fun i j I L=>False.elim (by have H:=(ov i j I).2;rw [H] at L; contradiction))
    (fun i _=>bd t i)
  have loadEq t i : (if special i then (1:R) else ρ t i)=
      (match owner i with | some j=>θ t j/s t | none=>1) := by
    cases I:special i
    · simp only [owner,I,Bool.false_eq_true,ite_false,ρ]
    · simp only [owner,I,ite_true]
  have N0 := nat_real_nonnegative n
  exact scaled_row_relative_score_unit_override W hw U F ρ special K ((n:R)*C) ((n:R)*B)
    pos (mul_nonneg N0 C0) (mul_nonneg N0 B0) large'
    (physical_virtual_owner_gram_vanish W o g s α θ N w lam L P D S Nw H G M H0 G0 M0 Nw0 owned free coarse sharp)
    (weighted_raw_forcing_from_entry_limits W Z' θ ρ (fun t i=>le_of_lt (S.tp t i)) pos
      (physical_virtual_owner_forcing_vanish W Z' o g s α θ N w lam L P D S Nw Q C M Q0 C0 Nw0 owned free f0 fs))
    rowSmall sameSmall sourceSmall (fun t=>(load t).2.1)
    (fun t=>by
      have E : (fun i=>(if special i then (1:R) else ρ t i)*realAbs (dot (W t i) (F t)))=
          (fun i=>(match owner i with | some j=>θ t j/s t | none=>1)*realAbs (dot (W t i) (F t))) :=
        funext (fun i=>congrArg (fun q:R=>q*realAbs (dot (W t i) (F t))) (loadEq t i))
      rw [E]
      exact (load t).2.2)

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
