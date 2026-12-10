import AWGNSingletonDeletionGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 1400000 in
/-- Project away the first of two regular anchor sites. The second is allowed
a bounded negative inner product with the first, while other sites must
be nearly normal to both anchors. -/
theorem regular_pair_first_projection {m d : Nat}
    (X : Fin ((m+1)+1)→Fin (d+1)→R) (s K δ η : R)
    (hu : ∀ i,dot (X i) (X i)=1)
    (hs : 0≤s) (hK : 0≤K) (hδ : 0≤δ) (hD : δ≤1/4)
    (ηp : 0<η)
    (neg : dot (X ((0:Fin (m+1)).succ)) (X 0)≤0)
    (sep : η*η≤1-dot (X ((0:Fin (m+1)).succ)) (X 0)*dot (X ((0:Fin (m+1)).succ)) (X 0))
    (cap : ∀ i j,i≠j→s*dot (X i) (X j)≤K)
    (tiny : ∀ i : Fin m,-δ≤dot (X i.succ.succ) (X 0) ∧ dot (X i.succ.succ) (X 0)≤δ)
    (tiny' : ∀ i : Fin m,-δ≤dot (X i.succ.succ) (X ((0:Fin (m+1)).succ)) ∧
      dot (X i.succ.succ) (X ((0:Fin (m+1)).succ))≤δ) :
    ∃ Y : Fin (m+1)→Fin d→R,(∀ i,dot (Y i) (Y i)=1) ∧
      (∀ i j : Fin m,i≠j→s*dot (Y i.succ) (Y j.succ)≤s*dot (X i.succ.succ) (X j.succ.succ)+7*K*δ) ∧
      (∀ i : Fin m,s*dot (Y i.succ) (Y 0)≤4*K/η) ∧
      (∀ i : Fin m,-(4*δ/η)≤dot (Y i.succ) (Y 0) ∧ dot (Y i.succ) (Y 0)≤4*δ/η) := by
  classical
  obtain ⟨F,F0⟩ := singleton_rotate_to_zero (X 0) (hu 0)
  let U := fun i : Fin (m+1)=>F.run (X i.succ)
  let a := fun i : Fin (m+1)=>U i 0
  let Z := fun i : Fin (m+1)=>fun j : Fin d=>U i j.succ
  have ad i : a i=dot (X i.succ) (X 0) := by
    have H := F.dot_preserve (X i.succ) (X 0)
    rw [F0,basis_dot] at H
    exact H
  have norm i : dot (Z i) (Z i)=1-a i*a i := by
    have H := (F.dot_preserve (X i.succ) (X i.succ)).trans (hu i.succ)
    change dot (U i) (U i)=1 at H
    rw [singleton_tail_dot] at H
    change a i*a i+dot (Z i) (Z i)=1 at H
    grind only
  have en i : ∃ u:R,0≤u ∧ u*u=1-a i*a i := by
    have H := AwgnFieldProjection.dot_self_nonneg (Z i)
    rw [norm] at H
    obtain ⟨u,hu,E⟩ := nonnegative_real_is_square (1-a i*a i) H
    exact ⟨u,hu,by grind only⟩
  let u := fun i=>Classical.choose (en i)
  have u0 i : 0≤u i := (Classical.choose_spec (en i)).1
  have u2 i : u i*u i=1-a i*a i := (Classical.choose_spec (en i)).2
  have close (i : Fin m) := singleton_tail_norm_close δ (a i.succ) (u i.succ) hδ (by grind)
    (by simpa only [ad] using tiny i) (u0 i.succ) (u2 i.succ)
  have ua : η≤u 0 := by
    have eq := u2 0
    have pos := u0 0
    have S : η*η≤u 0*u 0 := by rw [eq,ad];exact sep
    by_cases H : η≤u 0
    · exact H
    · have t := AwgnFieldToolkit.mul_pos (show 0<η-u 0 by grind only) (show 0<η+u 0 by grind only)
      grind only
  have up i : 0<u i := by
    refine Fin.cases (motive:=fun i=>0<u i) ?_ (fun j=>(close j).1) i
    grind only
  have cp : -1≤a 0 ∧ a 0≤0 := by
    have D : a 0≤0 := by rw [ad];exact neg
    have K := u2 0
    have M := mul_nonneg (u0 0) (u0 0)
    refine ⟨?_,D⟩
    by_cases B : -1≤a 0
    · exact B
    · have P := AwgnFieldToolkit.mul_pos (show 0< -1-a 0 by grind only) (show 0<1-a 0 by grind only)
      grind only
  let Y := fun i j=>Z i j/u i
  have yscale i : (fun j=>u i*Y i j)=Z i := by
    funext j
    have H := AwgnFieldToolkit.div_mul_cancel (a:=Z i j) (show u i≠0 by have C:=up i;grind only)
    dsimp [Y];grind only
  have dotZ i j : dot (Z i) (Z j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←yscale i,←yscale j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have rel i j : dot (X i.succ) (X j.succ)=a i*a j+(u i*u j)*dot (Y i) (Y j) := by
    have E := F.dot_preserve (X i.succ) (X j.succ)
    change dot (U i) (U j)=_ at E
    rw [singleton_tail_dot] at E
    change a i*a j+dot (Z i) (Z j)=_ at E
    rw [dotZ] at E
    exact E.symm
  have Yunit i : dot (Y i) (Y i)=1 := by
    have pos := AwgnFieldToolkit.mul_pos (up i) (up i)
    have e := rel i i
    rw [hu] at e
    have H := u2 i
    by_cases ne : dot (Y i) (Y i)=1
    · exact ne
    · exact False.elim (by
        have M := AwgnFieldToolkit.mul_pos pos (show 0<realAbs (dot (Y i) (Y i)-1) by
          have b := realAbs_bounds (dot (Y i) (Y i)-1)
          grind)
        unfold realAbs at M
        split at M <;> grind only)
  have ps (i : Fin m) : η/2≤u i.succ*u 0 := by
    have p := (close i).2
    have Q := mul_le_mul_of_nonneg_left ua (show 0≤(1:R)/2 by grind)
    have Rr := mul_le_mul_of_nonneg_right (show (1:R)/2≤u i.succ by grind) (u0 0)
    grind only
  refine ⟨Y,Yunit,?_,?_,?_⟩
  · intro i j ij
    have E := rel i.succ j.succ
    have A := cap i.succ.succ 0 (Fin.succ_ne_zero _)
    have B := cap j.succ.succ 0 (Fin.succ_ne_zero _)
    have J := cap i.succ.succ j.succ.succ (fun h=>ij (Fin.succ_inj.mp (Fin.succ_inj.mp h)))
    apply singleton_normalized_score_upper s K δ (a i.succ) (a j.succ) (u i.succ) (u j.succ) _ _ hs hK hδ hD
      (by simpa only [ad] using tiny i) (by simpa only [ad] using tiny j)
      (by rwa [ad]) (by rwa [ad]) (u0 _) (u0 _) (u2 _) (u2 _) J
    grind only
  · intro i
    have Eq := rel i.succ 0
    have Cai : s*a i.succ≤K := by rw [ad];exact cap _ _ (Fin.succ_ne_zero _)
    have Cbi := cap i.succ.succ ((0:Fin (m+1)).succ) (fun e=>Fin.succ_ne_zero i (Fin.succ_inj.mp e))
    have J := mul_le_mul_of_nonneg_left Cai (show 0≤ -a 0 by have H:=cp.2;grind only)
    have L := mul_le_mul_of_nonneg_right (show -a 0≤1 by have H:=cp.1;grind only) hK
    have Q : (4*K/η)*η=4*K := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have Kη : 0≤4*K/η := by
      by_cases H : 0≤4*K/η
      · exact H
      · have I := AwgnFieldToolkit.mul_pos (show 0< -(4*K/η) by grind only) ηp
        grind only
    have G := mul_le_mul_of_nonneg_right (ps i) Kη
    have uP := AwgnFieldToolkit.mul_pos (up i.succ) (up 0)
    let c := s*dot (Y i.succ) (Y 0)
    let U := u i.succ*u 0
    have V : U*c=s*dot (X i.succ.succ) (X ((0:Fin (m+1)).succ))-s*(a i.succ*a 0) := by
      have H := congrArg (fun x : R=>s*x) Eq
      change s*dot (X i.succ.succ) (X ((0:Fin (m+1)).succ))=
        s*(a i.succ*a 0+U*dot (Y i.succ) (Y 0)) at H
      rw [H]
      dsimp [c]
      grind only
    have nx : -(s*(a i.succ*a 0))≤K := by
      have T := le_trans J L
      grind only
    have O : U*c≤2*K := by rw [V];grind only
    have B : 2*K≤U*(4*K/η) := by
      change (η/2)*(4*K/η)≤U*(4*K/η) at G
      have I : (η/2)*(4*K/η)=2*K := by grind
      rwa [I] at G
    exact PlanarAux.planar_le_of_pos_mul_right uP (by
      have H := le_trans O B
      change c*U≤(4*K/η)*U
      grind only)
  · intro i
    have Eq := rel i.succ 0
    have Xb := tiny i
    rw [←ad] at Xb
    have Yb := tiny' i
    have p := mul_le_mul_of_nonneg_left Xb.1 (show 0≤ -a 0 by have C:=cp.2;grind only)
    have q := mul_le_mul_of_nonneg_left Xb.2 (show 0≤ -a 0 by have C:=cp.2;grind only)
    have h := mul_le_mul_of_nonneg_right (show -a 0≤1 by have C:=cp.1;grind only) hδ
    have Q : (4*δ/η)*η=4*δ := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have di : 0≤4*δ/η := by
      by_cases H : 0≤4*δ/η
      · exact H
      · have I := AwgnFieldToolkit.mul_pos (show 0< -(4*δ/η) by grind only) ηp
        grind only
    have G := mul_le_mul_of_nonneg_right (ps i) di
    have uP := AwgnFieldToolkit.mul_pos (up i.succ) (up 0)
    constructor
    · by_cases H : -(4*δ/η)≤dot (Y i.succ) (Y 0)
      · exact H
      · have P := AwgnFieldToolkit.mul_pos uP (show 0< -(4*δ/η)-dot (Y i.succ) (Y 0) by grind only)
        grind only
    · by_cases H : dot (Y i.succ) (Y 0)≤4*δ/η
      · exact H
      · have P := AwgnFieldToolkit.mul_pos uP (show 0<dot (Y i.succ) (Y 0)-4*δ/η by grind only)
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
