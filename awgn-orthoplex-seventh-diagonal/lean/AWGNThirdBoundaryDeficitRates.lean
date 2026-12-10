import AWGNPairExteriorDeficitRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

def boundarySources {a : Type} (A : Fin 3→a) (D : a) : Fin 4→a :=
  Fin.addCases (m:=3) (n:=1) A (fun _=>D)

@[simp] theorem boundarySources_old {a : Type} (A : Fin 3→a) (D : a) (i : Fin 3) :
    boundarySources A D (Fin.castAdd 1 i)=A i := by rw [boundarySources,Fin.addCases_left]

@[simp] theorem boundarySources_new {a : Type} (A : Fin 3→a) (D : a) (i : Fin 1) :
    boundarySources A D (Fin.natAdd 3 i)=D := by rw [boundarySources,Fin.addCases_right]

theorem same_scale_weight_ratio (x y u v c : R) (xp : 0<x) (up : 0<u)
    (hx : x*c=u) (hy : y*c=v) : y/x=v/u := by
  have X : (y/x)*x=y := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have U : (v/u)*u=v := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have W : (y/x)*u=v := by rw [←hx,←Lean.Grind.Semiring.mul_assoc,X,hy]
  apply AwgnFieldToolkit.le_antisymm
  all_goals apply positive_scale_le_cancel up
  all_goals grind only

theorem former_edge_cost_preserved_by_comparable_weights (s D x y p q : R)
    (D0 : 0≤D) (xp : 0<x) (yp : 0<y) (pp : 0<p) (qp : 0<q)
    (lo : x/2≤p) (hi : q≤2*y) :
    0≤s*s*D*q/p ∧ s*s*D*q/p≤4*(s*s*D*y/x) := by
  let Z := s*s*D
  let E := Z*q/p
  let B := Z*y/x
  have S : 0≤s*s := by
    by_cases H : 0≤s
    · exact mul_nonneg H H
    · have J := mul_nonneg (show 0≤ -s by grind only) (show 0≤ -s by grind only)
      grind only
  have Z0 : 0≤Z := mul_nonneg S D0
  have ep : E*p=Z*q := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have bx : B*x=Z*y := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have E0 : 0≤E := by
    by_cases H : 0≤E
    · exact H
    · have M := mul_pos (show 0< -E by grind only) pp
      have K := mul_nonneg Z0 (le_of_lt qp);grind only
  have B0 : 0≤B := by
    by_cases H : 0≤B
    · exact H
    · have M := mul_pos (show 0< -B by grind only) xp
      have K := mul_nonneg Z0 (le_of_lt yp);grind only
  refine ⟨E0,?_⟩
  change E≤4*B
  apply positive_scale_le_cancel pp
  have J := mul_le_mul_of_nonneg_left hi Z0
  have L := mul_le_mul_of_nonneg_left lo (mul_nonneg (by grind only : (0:R)≤4) B0)
  grind only

set_option maxHeartbeats 1500000 in
/-- Upgrading a balanced three-block macro by one last source preserves
all former ordered row budgets. New edges use the true second-macro
scale and the newest exterior scale. -/
theorem third_boundary_ordered_gap_rates {d : Nat}
    (A : Nat→Fin 3→Fin d→R) (B : Nat→Fin d→R) (old adj : Nat→Fin 3→R)
    (γ : Nat→Fin 3→R) (r u μ s : Nat→R) (K : R)
    (op : ∀ t i,0<old t i) (ap : ∀ t i,0<adj t i) (gp : ∀ t i,0<γ t i)
    (rp : ∀ t,0<r t) (up : ∀ t,0<u t) (μp : ∀ t,0<μ t)
    (ob : ∀ t i,γ t i*finSum (old t)=old t i)
    (compare : ∀ t i,old t i/2≤adj t i ∧ adj t i≤2*old t i)
    (cap : ∀ t i j,i≠j→dot (boundarySources (A t) (B t) i) (boundarySources (A t) (B t) j)≤K)
    (oldL : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*γ t j/γ t i) 0)
    (sL : ∀ i,RealConverges (fun t=>s t/(μ t*old t i)) 0)
    (sB : RealConverges (fun t=>s t/u t) 0)
    (c : R) (cp : 0<c) (rL : RealConverges (fun t=>μ t*r t/u t) c)
    (gap : ∀ i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→μ t*old t i*u t*(K-dot (A t i) (B t))≤C) :
    ∀ i j : Fin 4,RealConverges
      (fun t=>s t*s t*zeroSelfDeficit (boundarySources (A t) (B t)) K i j*
        normalizedWeights (boundarySources (adj t) (r t)) j/normalizedWeights (boundarySources (adj t) (r t)) i) 0 := by
  classical
  let X := fun t=>boundarySources (A t) (B t)
  let M := fun t=>boundarySources (adj t) (r t)
  let Sc := fun t=>boundarySources (fun i=>μ t*old t i) (u t)
  let W := fun t=>normalizedWeights (M t)
  let D := fun t i j=>zeroSelfDeficit (X t) K i j
  have mp t (i : Fin 4) : 0<M t i :=
    Fin.addCases (m:=3) (n:=1) (fun i=>by simpa only [M,boundarySources_old] using ap t i)
      (fun i=>by simpa only [M,boundarySources_new] using rp t) i
  have sp t (i : Fin 4) : 0<Sc t i :=
    Fin.addCases (m:=3) (n:=1) (fun i=>by simpa only [Sc,boundarySources_old] using mul_pos (μp t) (op t i))
      (fun i=>by simpa only [Sc,boundarySources_new] using up t) i
  have ms t : 0<finSum (M t) := positive_weight_mass _ (by omega) (mp t)
  have wP t i : 0<W t i := by
    have K := mul_pos (mp t i) (inverse_positive_of_positive _ (ms t))
    dsimp [W,normalizedWeights]
    grind only
  have wm t i : W t i*finSum (M t)=M t i := AwgnFieldToolkit.div_mul_cancel (by have H:=ms t;grind only)
  let g := fun t=>μ t*finSum (M t)
  have gP t : 0<g t := mul_pos (μp t) (ms t)
  have changeW t i : g t*W t i=μ t*M t i := by have H:=wm t i;dsimp [g];grind only
  obtain ⟨ell,upp,ell0,upp0,J,Jh⟩ := positive_sequence_family_boxes
    (fun t (_ : Fin 1)=>μ t*r t/u t) (fun _=>c) (fun _=>rL) (fun _=>cp)
  let L := if ell≤1/2 then ell else 1/2
  let U := upp+2
  have LP : 0<L := by unfold L;split <;> grind only
  have UP : 0<U := by unfold U;grind only
  have Lell : L≤ell := by unfold L;split <;> grind only
  have Lh : L≤1/2 := by unfold L;split <;> grind only
  have boxes t (jt : J≤t) (i : Fin 4) : L*Sc t i≤g t*W t i ∧ g t*W t i≤U*Sc t i := by
    rw [changeW]
    refine Fin.addCases (m:=3) (n:=1) (fun i=>?_) (fun i=>?_) i
    · simp only [M,Sc,boundarySources_old]
      have P := mul_le_mul_of_nonneg_right Lh (le_of_lt (mul_pos (μp t) (op t i)))
      have A := mul_le_mul_of_nonneg_left (compare t i).1 (le_of_lt (μp t))
      have B := mul_le_mul_of_nonneg_left (compare t i).2 (le_of_lt (μp t))
      have C := mul_nonneg (le_of_lt upp0) (le_of_lt (mul_pos (μp t) (op t i)))
      dsimp [U]
      grind only
    · simp only [M,Sc,boundarySources_new]
      have A := mul_le_mul_of_nonneg_right (Jh t jt i).1 (le_of_lt (up t))
      have B := mul_le_mul_of_nonneg_right (Jh t jt i).2 (le_of_lt (up t))
      have C : (μ t*r t/u t)*u t=μ t*r t := AwgnFieldToolkit.div_mul_cancel (by have H:=up t;grind only)
      rw [C] at A B
      have T := mul_le_mul_of_nonneg_right Lell (le_of_lt (up t))
      have Z := mul_nonneg (show (0:R)≤2 by grind only) (le_of_lt (up t))
      exact ⟨AwgnFieldToolkit.le_trans T A,by dsimp [U];grind only⟩
  have sH (i : Fin 4) : RealConverges (fun t=>s t/Sc t i) 0 :=
    Fin.addCases (m:=3) (n:=1) (fun i=>by simpa only [Sc,boundarySources_old] using sL i)
      (fun i=>by simpa only [Sc,boundarySources_new] using sB) i
  have transfer i j (hc : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→Sc t i*Sc t j*D t i j≤C) :
      RealConverges (fun t=>s t*s t*D t i j*W t j/W t i) 0 := by
    obtain ⟨C,C0,N,H⟩ := hc
    exact weighted_deficit_rate_from_comparability s (fun t=>D t i j) (fun t=>Sc t i) (fun t=>Sc t j)
      (fun t=>W t i) (fun t=>W t j) g C L U C0 LP UP
      (fun t=>zeroSelfDeficit_nonnegative _ _ (cap t) i j)
      (fun t=>sp t i) (fun t=>sp t j) (fun t=>wP t i) (fun t=>wP t j) gP (sH i)
      ⟨N+J,fun t ht=>⟨H t (by omega),(boxes t (by omega) i).1,(boxes t (by omega) j).2⟩⟩
  have oo i j t : D t (Fin.castAdd 1 i) (Fin.castAdd 1 j)=zeroSelfDeficit (A t) K i j := by
    unfold D zeroSelfDeficit
    simp only [X,boundarySources_old]
    by_cases H : i=j
    · subst j;simp
    · have E : Fin.castAdd 1 i≠Fin.castAdd 1 j := fun z=>H (Fin.ext (congrArg (fun i : Fin 4=>i.val) z))
      rw [ite_eq_right H,ite_eq_right E]
  have crossD (i : Fin 3) (j : Fin 1) t : D t (Fin.castAdd 1 i) (Fin.natAdd 3 j)=K-dot (A t i) (B t) := by
    unfold D zeroSelfDeficit
    simp only [X,boundarySources_old,boundarySources_new]
    have E : Fin.castAdd 1 i≠Fin.natAdd 3 j := by
      intro H;have J:=congrArg (fun x : Fin 4=>x.val) H;change i.val=3+j.val at J;omega
    rw [ite_eq_right E]
  have sym t i j : D t i j=D t j i := by
    unfold D zeroSelfDeficit
    by_cases H:i=j
    · subst j;rfl
    · rw [ite_eq_right H,ite_eq_right (Ne.symm H),dot_comm]
  intro i j
  refine Fin.addCases (m:=3) (n:=1) (fun i=>?_) (fun i=>?_) i <;>
    refine Fin.addCases (m:=3) (n:=1) (fun j=>?_) (fun j=>?_) j
  · have bnd := limit_mul _ _ _ _ (limit_const (4:R)) (oldL i j)
    rw [AwgnFieldToolkit.mul_zero] at bnd
    have rateL := fun t=>former_edge_cost_preserved_by_comparable_weights (s t)
      (zeroSelfDeficit (A t) K i j) (old t i) (old t j) (adj t i) (adj t j)
      (by rw [←oo];exact zeroSelfDeficit_nonnegative _ _ (cap t) _ _)
      (op t i) (op t j) (ap t i) (ap t j) (compare t i).1 (compare t j).2
    intro ε ep
    obtain ⟨N,H⟩ := bnd ε ep
    refine ⟨N,fun t nt=>?_⟩
    have qa := same_scale_weight_ratio (γ t i) (γ t j) (old t i) (old t j) _
      (gp t i) (op t i) (ob t i) (ob t j)
    have qb := same_scale_weight_ratio (W t (Fin.castAdd 1 i)) (W t (Fin.castAdd 1 j)) (adj t i) (adj t j) _
      (wP t _) (ap t i) (by simpa only [M,boundarySources_old] using wm t (Fin.castAdd 1 i))
      (by simpa only [M,boundarySources_old] using wm t (Fin.castAdd 1 j))
    have L := H t nt
    have Z := rateL t
    have Eq : s t*s t*D t (Fin.castAdd 1 i) (Fin.castAdd 1 j)*W t (Fin.castAdd 1 j)/W t (Fin.castAdd 1 i)=
      s t*s t*zeroSelfDeficit (A t) K i j*adj t j/adj t i := by rw [oo];grind only
    have E : s t*s t*zeroSelfDeficit (A t) K i j*γ t j/γ t i=
      s t*s t*zeroSelfDeficit (A t) K i j*old t j/old t i := by grind only
    dsimp only at L
    rw [E] at L
    let Y := s t*s t*D t (Fin.castAdd 1 i) (Fin.castAdd 1 j)*W t (Fin.castAdd 1 j)/W t (Fin.castAdd 1 i)
    change Y-0<ε ∧ 0-Y<ε
    unfold Y
    rw [Eq]
    grind only
  · apply transfer
    obtain ⟨C,C0,N,H⟩ := gap i
    exact ⟨C,C0,N,fun t nt=>by rw [crossD];simpa only [Sc,boundarySources_old,boundarySources_new] using H t nt⟩
  · apply transfer
    obtain ⟨C,C0,N,H⟩ := gap j
    exact ⟨C,C0,N,fun t nt=>by
      rw [sym,crossD]
      simp only [Sc,boundarySources_old,boundarySources_new]
      have L := H t nt
      grind only⟩
  · have e : i=j := Fin.ext (by have I:=i.isLt;have J:=j.isLt;omega)
    subst j
    apply limit_congr_eventually_equal _ _ _ (limit_const 0)
    exact ⟨0,fun t _=>by simp [zeroSelfDeficit,AwgnFieldToolkit.mul_zero];grind only⟩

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
