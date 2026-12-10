import AWGNRegularSingletonProbeRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

noncomputable def pairRegularDerivativeRow (r : Nat) (e : R) : Fin (2+r)→R :=
  pairRegularSites (Fin.cases e (fun _=> -e)) (fun _=>0)

theorem pair_regular_derivative_row_coordinates {r d : Nat}
    (X : Fin (2+r)→Fin d→R) (δ : R) :
    coordinates X (pairRegularDerivativeRow r δ)=
      (fun j=>δ*(X (pairRegularA 0) j-X (pairRegularA 1) j)) := by
  funext j
  unfold coordinates
  rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=r)]
  change finSum (fun i=>pairRegularDerivativeRow r δ (pairRegularA i)*X (pairRegularA i) j)+
    finSum (fun i=>pairRegularDerivativeRow r δ (pairRegularB i)*X (pairRegularB i) j)=_
  simp only [pairRegularDerivativeRow,pairRegular_A,pairRegular_B,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
  change δ*X (pairRegularA 0) j+((-δ)*X (pairRegularA 1) j+0)+0=_
  grind only

theorem real_abs_neg_transport (x : R) : realAbs (-x)=realAbs x := by
  unfold realAbs
  split <;> split <;> grind only

set_option maxHeartbeats 9000000 in
theorem pair_regular_prior_probe_rows {r d : Nat}
    (X : Nat→Fin (2+r)→Fin d→R) (z : Nat→Fin r→R)
    (δ g w : Nat→R) (α α' : Nat→Fin 2→R) (η : Nat→Fin (2+r)→R)
    (e : Fin d→R) (v : Fin r→Fin d→R) (C : Fin r→R)
    (gp : ∀ t,0<g t) (wp : ∀ t,0<w t) (ep : ∀ t i,0<η t i)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (δ0 : ∀ t,0≤δ t)
    (pos : ∀ t i,0<z t i) (Cp : ∀ i,0<C i) (lo : ∀ t i,α t i≤2*α' t i)
    (aEq : ∀ t i,g t*η t (pairRegularA i)=w t*α' t i)
    (bL : ∀ i,RealConverges (fun t=>g t*η t (pairRegularB i)/z t i) (C i))
    (δL : ∀ j,RealConverges (fun t=>δ t*(X t (pairRegularA 0) j-X t (pairRegularA 1) j)) (e j))
    (vL : ∀ i j,RealConverges (fun t=>z t i*X t (pairRegularB i) j) (v i j))
    (δroom : ∀ i,∃ N,∀ t,N≤t→δ t/(w t*α t i)≤2) :
    ∃ D : Nat→Fin (r+1)→Fin (2+r)→R,
      (∀ i j,RealConverges (fun t=>coordinates (X t) (D t i) j)
        (Fin.cases (motive:=fun _=>Fin d→R) e v i j)) ∧
      ∀ i l,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t i l/(g t*η t l))≤B := by
  classical
  let D := fun t=>Fin.cases (motive:=fun _ : Fin (r+1)=>Fin (2+r)→R)
    (pairRegularDerivativeRow r (δ t)) (fun i l=>if l=pairRegularB i then z t i else 0)
  have B i := singleton_probe_row_has_prior_room X (pairRegularB i) (fun t=>z t i) g η (v i)
     (C i) (Cp i) (fun t=>pos t i) gp ep (bL i) (vL i)
  refine ⟨D,?_,?_⟩
  · intro i j
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>coordinates (X t) (D t i) j)
        (Fin.cases (motive:=fun _=>Fin d→R) e v i j)) ?_ ?_ i
    · simpa only [D,Fin.cases_zero,pair_regular_derivative_row_coordinates] using δL j
    · intro i
      exact (B i).1 j
  · intro i
    refine Fin.cases (motive:=fun i=>∀ l,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t i l/(g t*η t l))≤B) ?_ ?_ i
    · refine Fin.addCases (motive:=fun l=>∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t 0 l/(g t*η t l))≤B) ?_ ?_
      · intro j
        have base t (ht : δ t/(w t*α t j)≤2) : realAbs (δ t/(w t*α' t j))≤4 := by
          have pp := mul_pos (wp t) (ap t j)
          have qq := mul_pos (wp t) (ap' t j)
          have L0 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (lo t j) (le_of_lt (wp t))
          have N0 := frame_div_nonnegative (δ t) (w t*α t j) (δ0 t) pp
          have M0 := frame_div_nonnegative (δ t) (w t*α' t j) (δ0 t) qq
          have E := div_mul_cancel (a:=δ t) (show w t*α t j≠0 by grind only)
          have I := div_mul_cancel (a:=δ t) (show w t*α' t j≠0 by grind only)
          have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left L0 N0
          have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right ht (le_of_lt qq)
          have Q : (δ t/(w t*α' t j))*(w t*α' t j)≤4*(w t*α' t j) := by grind only
          have V : δ t/(w t*α' t j)≤4 := by
            apply positive_scale_le_cancel qq
            rw [AwgnFieldToolkit.mul_comm (w t*α' t j) (δ t/(w t*α' t j)),
                AwgnFieldToolkit.mul_comm (w t*α' t j) (4:R)]
            exact Q
          unfold realAbs
          split <;> grind only
        obtain ⟨N,H⟩ := δroom j
        refine ⟨4,by grind only,N,fun t ht=>?_⟩
        change realAbs (D t 0 (pairRegularA j)/(g t*η t (pairRegularA j)))≤4
        rw [aEq]
        have Z := base t (H t ht)
        have E : ∀ a b:R,(-a)/b= -(a/b) := by intros;grind only
        have eq (l : Fin 2) : realAbs (D t 0 (pairRegularA l)/(w t*α' t l))=
            realAbs (δ t/(w t*α' t l)) := by
          refine Fin.cases (motive:=fun l=>realAbs (D t 0 (pairRegularA l)/(w t*α' t l))=
            realAbs (δ t/(w t*α' t l))) ?_ ?_ l
          · simp only [D,Fin.cases_zero,pairRegularDerivativeRow,pairRegular_A]
          · intro l
            simp only [D,Fin.cases_zero,pairRegularDerivativeRow,pairRegular_A,Fin.cases_succ,E,real_abs_neg_transport]
        rwa [eq]
      · intro j
        refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
        change realAbs (D t 0 (pairRegularB j)/(g t*η t (pairRegularB j)))≤0
        simp only [D,Fin.cases_zero,pairRegularDerivativeRow,pairRegular_B]
        have Z : (0:R)/(g t*η t (pairRegularB j))=0 := by grind only
        rw [Z]
        unfold realAbs
        split <;> grind only
    · intro i l
      exact (B i).2 l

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
