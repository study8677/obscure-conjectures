import AWGNPhysicalOwnRows
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum finSum_nonneg finSum_scale coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 1500000 in
/-- For a physical owner frame, project the weighted source centroid only
against the axes from its own blocks. The two relative bounds are uniform
over arbitrary disjoint receivers. -/
theorem physical_source_axis_family_coefficients {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (A : Fin a→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (s : Nat→R)
    (good : CentroidBlock m→Prop) (og : ∀ i,good (o i))
    (K H Q S G : R) (s0 : ∀ t,0≤s t)
    (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t i j,realAbs (dot (Z t (A i)) (W t j))≤(Q*s t)*N t (A i)*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i j,o j≠A i→realAbs (dot (W t j) (Z t (A i)))≤(S*s t)*(K-dot (Z t (o j)) (Z t (A i)))) →
    (∀ t i D,good D→(∀ j,D≠A j)→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t i D,good D→(∀ j,D≠A j)→dot (Z t (A i)) (Z t D)≤K) →
    ∃ r : Nat,∃ p : Fin r→Fin n,∃ ρ : Fin r→Fin a,
      (∀ i,o (p i)=A (ρ i)) ∧ (∀ i,(∃ j,o i=A j)→∃ k,p k=i) ∧
      (∀ i j,p i=p j→i=j) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
        ∀ (α : Nat→Fin a→R) (LA : Nat→R),
        (∀ t,0≤LA t) → (∀ t i,0≤α t i) → (∀ t,finSum (α t)=1) →
        (∀ t i,N t (A i)≤LA t*α t i) →
        let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
        let P := fun t=>2*(Q*finSum (fun i=>α t i*N t (A i)))
        let aE := fun t=>s t*s t*P t*((n:R)*LA t)
        let res := fun t=>orthogonalResidual (fun i=>W t (p i)) (h t) (U t)
        (∀ t D,good D→(∀ j,D≠A j)→
          realAbs (dot (U t) (Z t D)-dot (res t) (Z t D))≤(S*aE t)*(K-dot (U t) (Z t D))) ∧
        (∀ t i,realAbs (projectionCoefficients (fun i=>W t (p i)) (h t) (U t) i)≤(s t*P t)*N t (o (p i))) ∧
        (∀ t i,(∀ j,o i≠A j)→
          realAbs (dot (W t i) (res t))≤(s t*(S+G*aE t))*(K-dot (U t) (Z t (o i)))) := by
  classical
  intro N gc xc small gs xs ys upper
  let SA := fun i=>decide (∃ j,o i=A j)
  obtain ⟨r,v,f,π,q,eq,hp,hq,ha,hb,hf⟩ := finite_row_owners_three_groups SA (fun _=>false)
  let p := fun i : Fin r=>π (triA i)
  have owners i : ∃ j,o (p i)=A j := of_decide_eq_true (ha i)
  let ρ := fun i=>Classical.choose (owners i)
  have oρ i : o (p i)=A (ρ i) := Classical.choose_spec (owners i)
  have covers i (hi : ∃ j,o i=A j) : ∃ k,p k=i := by
    have yes : SA i=true := decide_eq_true hi
    have H : SA (π (q i))=true := by rwa [hq]
    have prep (j : Fin ((r+v)+f)) (hj : SA (π j)=true) : ∃ k,p k=π j := by
      refine Fin.addCases (fun j=>?_) (fun j=>?_) j hj
      · refine Fin.addCases (fun l _=>⟨l,rfl⟩) (fun l hl=>?_ ) j
        have E := (hb l).1
        change SA (π (triB l))=true at hl
        rw [E] at hl
        contradiction
      · intro hj
        have E := (hf j).1
        change SA (π (triF j))=true at hj
        rw [E] at hj
        contradiction
    obtain ⟨j,hj⟩ := prep (q i) H
    exact ⟨j,hj.trans (hq i)⟩
  let E := fun t i=>W t (p i)
  have hE t : CoordinateIndependent (E t) :=
    independent_triA_rows (fun i=>W t (π i)) ((orthogonal_residual_reindex_size eq _ π q hp hq (hW t)).choose)
  have pinj i j (h : p i=p j) : i=j := by
    have B := (hp (triA i)).symm.trans ((congrArg q h).trans (hp (triA j)))
    exact Fin.ext (congrArg (fun i : Fin ((r+v)+f)=>i.val) B)
  refine ⟨r,p,ρ,oρ,covers,pinj,hE,?_⟩
  intro α LA la0 α0 α1 bal U P aE L
  have axis t i j : axisDefect (E t) i j=axisDefect (W t) (p i) (p j) := by
    by_cases h : i=j
    · subst j; simp [axisDefect,E]
    · have h' : p i≠p j := by
        intro zz
        have H := (hp (triA i)).symm.trans ((congrArg q zz).trans (hp (triA j)))
        exact h (Fin.ext (congrArg (fun i : Fin ((r+v)+f)=>i.val) H))
      simp [axisDefect,E,h,h']
  have amount (t : Nat) :
      finSum (fun i=>N t (o (p i))*N t (o (p i)))≤finSum (fun i=>N t (o i)*N t (o i)) := by
    have J : finSum (fun i=>N t (o (π i))*N t (o (π i)))=
        finSum (fun i=>N t (o i)*N t (o i)) := by
      subst n
      exact fin_sum_reindex π q hp hq (fun i=>N t (o i)*N t (o i))
    rw [←J]
    rw [finSum_three_blocks]
    have B : 0≤finSum (fun i : Fin v=>N t (o (π (triB (a:=r) (f:=f) i)))*N t (o (π (triB (a:=r) (f:=f) i)))) :=
      finSum_nonneg _ (fun i=>mul_nonneg (centroid_raw_profile_nonneg (Z t (o (π (triB i))))) (centroid_raw_profile_nonneg (Z t (o (π (triB i))))))
    have F : 0≤finSum (fun i : Fin f=>N t (o (π (triF (a:=r) (b:=v) i)))*N t (o (π (triF (a:=r) (b:=v) i)))) :=
      finSum_nonneg _ (fun i=>mul_nonneg (centroid_raw_profile_nonneg (Z t (o (π (triF i))))) (centroid_raw_profile_nonneg (Z t (o (π (triF i))))))
    dsimp [p]
    grind only
  have P0 t : 0≤P t := mul_nonneg (by grind only) (mul_nonneg Q0
    (finSum_nonneg _ (fun i=>mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))))
  have coeff t i : realAbs (projectionCoefficients (E t) (hE t) (U t) i)≤(s t*P t)*N t (o (p i)) := by
    have Hs := mul_nonneg H0 (mul_nonneg (s0 t) (s0 t))
    have cs := le_trans (mul_le_mul_of_nonneg_left (amount t) Hs) (small t)
    have H' := (weighted_source_profile (E t) (hE t) (fun i=>Z t (A i)) (α t)
      (fun i=>N t (A i)) (fun i=>N t (o (p i))) (Q*s t) (H*(s t*s t))
      (mul_nonneg Q0 (s0 t)) Hs (α0 t) (fun i=>centroid_raw_profile_nonneg _)
      (fun i=>centroid_raw_profile_nonneg _) (fun i j=>by rw [axis];exact gc t (p i) (p j))
      cs (fun i j=>xc t i (p j)) i).2
    dsimp [P]
    grind only
  have own t i : N t (o (p i))≤LA t*α t (ρ i) := by rw [oρ];exact bal t (ρ i)
  have Kcap t D (Dg : good D) (dis : ∀ j,D≠A j) : dot (U t) (Z t D)≤K := by
    rw [dot_comm]
    unfold U
    rw [dot_coordinates]
    have C := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (Z t D) (Z t (A i))) (fun i=>K*α t i) (fun i=>by
        rw [dot_comm]
        have H := mul_le_mul_of_nonneg_left (upper t i D Dg dis) (α0 t i)
        grind only)
    rw [finSum_scale,α1] at C
    grind only
  have nr : (r:R)≤(n:R) := nat_real_le (by omega)
  refine ⟨?_,coeff,?_⟩
  · intro t D Dg dis
    have θ := own_row_projection_relative_error (E t) (hE t) (fun i=>Z t (A i)) (Z t D)
      ρ (α t) (fun i=>N t (o (p i))) K (s t*P t) (S*s t) (LA t)
      (mul_nonneg (s0 t) (P0 t)) (mul_nonneg S0 (s0 t)) (la0 t) (α0 t) (α1 t)
      (fun i=>upper t i D Dg dis) (own t) (coeff t)
      (fun i=>by have H:=ys t (p i) D Dg dis (by rw [oρ];exact Ne.symm (dis _)); rwa [oρ] at H)
    have D0 : 0≤K-dot (U t) (Z t D) := by have H:=Kcap t D Dg dis;grind only
    have T := mul_le_mul_of_nonneg_left nr (mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (P0 t))
      (la0 t)) (mul_nonneg S0 (s0 t)))
    have T' := AwgnFieldToolkit.mul_le_mul_of_nonneg_right T D0
    have T'' := le_trans θ T'
    have eq : s t*P t*LA t*(S*s t)*(n:R)=S*aE t := by dsimp [aE];grind only
    rwa [eq] at T'' 
  · intro t i dis
    have θ := own_row_external_axis_relative (E t) (hE t) (fun j=>Z t (A j))
      (Z t (o i)) (W t i) ρ (α t) (fun j=>N t (o (p j))) K
      (s t*P t) (S*s t) (G*(s t*s t)) (LA t)
      (mul_nonneg (s0 t) (P0 t)) (mul_nonneg S0 (s0 t))
      (mul_nonneg G0 (mul_nonneg (s0 t) (s0 t))) (la0 t) (α0 t) (α1 t)
      (fun j=>upper t j (o i) (og i) dis) (own t) (coeff t)
      (fun j=>by have H:=xs t j i (dis j); rwa [dot_comm (Z t (o i))] at H)
      (fun j=>by
        have H:=gs t i (p j) (by rw [oρ];exact dis _)
        rw [oρ,dot_comm (Z t (o i))] at H
        have diff : i≠p j := by intro e;exact dis (ρ j) (by rw [e,oρ])
        have EE : axisDefect (W t) i (p j)= -(dot (W t i) (W t (p j))) := by
          simp only [axisDefect,diff,ite_false]
          grind only
        rw [EE] at H
        change realAbs (dot (W t i) (W t (p j)))≤_
        have F : realAbs (-(dot (W t i) (W t (p j))))=realAbs (dot (W t i) (W t (p j))) := by
          unfold realAbs
          split <;> split <;> grind only
        rwa [F] at H)
    have D0 : 0≤K-dot (U t) (Z t (o i)) := by have H:=Kcap t (o i) (og i) dis;grind only
    have T := mul_le_mul_of_nonneg_left nr (mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (P0 t))
      (la0 t)) (mul_nonneg G0 (mul_nonneg (s0 t) (s0 t))))
    have LU : S*s t+s t*P t*LA t*(G*(s t*s t))*(r:R)≤s t*(S+G*aE t) := by
      have eq : s t*(S+G*aE t)=S*s t+s t*P t*LA t*(G*(s t*s t))*(n:R) := by
        dsimp [aE]
        grind only
      rw [eq]
      grind only
    exact le_trans θ (AwgnFieldToolkit.mul_le_mul_of_nonneg_right LU D0)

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
