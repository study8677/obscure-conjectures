import AWGNFourInteriorDeficitRates
import AWGNStableThreeReferenceBalance
import AWGNCentroidInputBound

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt le_trans mul_le_mul_of_nonneg_right mul_le_mul_of_nonneg_left)

def pairExteriorSources {a : Type} {h : Nat} (A : Fin 2→a) (B : Fin h→a) : Fin (2+h)→a :=
  Fin.addCases (m:=2) (n:=h) A B

@[simp] theorem pairExteriorSources_left {a : Type} {h : Nat}
    (A : Fin 2→a) (B : Fin h→a) (i : Fin 2) :
    pairExteriorSources A B (Fin.castAdd h i)=A i := by rw [pairExteriorSources,Fin.addCases_left]

@[simp] theorem pairExteriorSources_right {a : Type} {h : Nat}
    (A : Fin 2→a) (B : Fin h→a) (i : Fin h) :
    pairExteriorSources A B (Fin.natAdd 2 i)=B i := by rw [pairExteriorSources,Fin.addCases_right]

private theorem general_primary_pair_deficit_cost_bound {d : Nat}
    (X : Fin 2→Fin d→R) (α θ : Fin 2→R) (s LA K : R)
    (s0 : 0≤s) (K0 : 0≤K) (la0 : 0≤LA) (A0 : ∀ i,0<α i) (T0 : ∀ i,0<θ i)
    (lo : ∀ i,α i/2≤θ i) (hi : ∀ i,θ i≤2*α i)
    (bal : ∀ i,centroidRawProfile (X i)≤LA*α i)
    (cap : ∀ i j,i≠j→dot (X i) (X j)≤K)
    (i j : Fin 2) :
    0≤s*s*zeroSelfDeficit X K i j*θ j/θ i ∧
    s*s*zeroSelfDeficit X K i j*θ j/θ i≤
      (4*(K+1))*(s*s*LA*finSum (fun h=>α h*centroidRawProfile (X h))) := by
  let N := fun i=>centroidRawProfile (X i)
  let D := zeroSelfDeficit X K i j
  let v := s*s*D*θ j/θ i
  have dn := zeroSelfDeficit_nonnegative X K cap i j
  have nn i : 0≤N i := centroid_raw_profile_nonneg _
  have s2 := mul_nonneg s0 s0
  have ve : v*θ i=s*s*D*θ j := AwgnFieldToolkit.div_mul_cancel (by have H:=T0 i;grind only)
  have v0 : 0≤v := by
    by_cases h : 0≤v
    · exact h
    · have P:=mul_pos (show 0< -v by grind only) (T0 i)
      have W:=mul_nonneg (mul_nonneg s2 dn) (le_of_lt (T0 j))
      grind only
  refine ⟨v0,?_⟩
  have K1 : 0≤K+1 := by grind only
  have dn1 : D≤(K+1)*N i*N j := by
    unfold D zeroSelfDeficit
    by_cases h : i=j
    · rw [ite_eq_left h]
      exact mul_nonneg (mul_nonneg K1 (nn i)) (nn j)
    · rw [ite_eq_right h]
      unfold N centroidRawProfile
      have C := (coord_dot_size_bound (X i) (X j)).1
      have M := mul_nonneg (coord_size_nonnegative (X i)) (coord_size_nonnegative (X j))
      have P := mul_nonneg K0 (coord_size_nonnegative (X i))
      have Q := mul_nonneg K0 (coord_size_nonnegative (X j))
      have I := mul_nonneg K0 M
      have J := coord_size_nonnegative (X i)
      have L := coord_size_nonnegative (X j)
      grind only
  let q := finSum (fun h=>α h*N h)
  have q0 : 0≤q := AwgnFieldProjection.finSum_nonneg _ (fun h=>mul_nonneg (le_of_lt (A0 h)) (nn h))
  have qb := finite_sum_entry_le (fun h=>α h*N h)
    (fun h=>mul_nonneg (le_of_lt (A0 h)) (nn h)) j
  have m1 := mul_le_mul_of_nonneg_right dn1 (mul_nonneg s2 (le_of_lt (T0 j)))
  have m2 := mul_le_mul_of_nonneg_left (hi j) (mul_nonneg s2 (mul_nonneg (mul_nonneg K1 (nn i)) (nn j)))
  have m3 := mul_le_mul_of_nonneg_right (bal i) (mul_nonneg (mul_nonneg (mul_nonneg s2 K1)
      (show (0:R)≤2 by grind only)) (mul_nonneg (le_of_lt (A0 j)) (nn j)))
  have m4 := mul_le_mul_of_nonneg_left qb (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s2 K1)
      (show (0:R)≤2 by grind only)) la0) (le_of_lt (A0 i)))
  have m5 := mul_le_mul_of_nonneg_right (lo i) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s2 K1)
      (show (0:R)≤4 by grind only)) la0) q0)
  apply positive_scale_le_cancel (T0 i)
  change θ i*v≤θ i*((4*(K+1))*(s*s*LA*q))
  rw [AwgnFieldToolkit.mul_comm (θ i) v,ve]
  grind only

private theorem general_limit_nonnegative_under_eventual_envelope (x y : Nat→R)
    (yL : RealConverges y 0) (h : ∃ N,∀ t,N≤t→0≤x t ∧ x t≤y t) :
    RealConverges x 0 := by
  intro ε ep
  obtain ⟨J,H⟩ := yL ε ep
  obtain ⟨N,NH⟩ := h
  refine ⟨J+N,fun t jt=>?_⟩
  have D := H t (by omega)
  have C := NH t (by omega)
  grind only

/-- Transfer a pair/exterior balance into every ordered row cost. The
first pair keeps its proven internal budget; exterior scales may differ. -/
theorem pair_exterior_ordered_gap_rates {d h : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin h→Fin d→R) (α θ : Nat→Fin 2→R) (r u : Nat→Fin h→R) (w s LA : Nat→R) (K : R)
    (K0 : 0≤K) (s0 : ∀ t,0≤s t) (la0 : ∀ t,0≤LA t)
    (ap : ∀ t i,0<α t i) (tp : ∀ t i,0<θ t i) (rp : ∀ t i,0<r t i)
    (up : ∀ t i,0<u t i) (wp : ∀ t,0<w t)
    (lo : ∀ t i,α t i/2≤θ t i) (hi : ∀ t i,θ t i≤2*α t i)
    (bal : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (old : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (cap : ∀ t i j,i≠j→dot (pairExteriorSources (A t) (B t) i) (pairExteriorSources (A t) (B t) j)≤K)
    (aL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (bL : ∀ i,RealConverges (fun t=>s t/u t i) 0)
    (v : Fin h→R) (vp : ∀ i,0<v i)
    (rL : ∀ i,RealConverges (fun t=>w t*r t i/u t i) (v i))
    (ab : ∀ i j,∃ C : R,0≤C ∧ ∃ N,∀ t,N≤t→w t*α t i*u t j*(K-dot (A t i) (B t j))≤C)
    (bb : ∀ i j,∃ C : R,0≤C ∧ ∃ N,∀ t,N≤t→u t i*u t j*zeroSelfDeficit (B t) K i j≤C) :
    ∀ i j : Fin (2+h),RealConverges
      (fun t=>s t*s t*zeroSelfDeficit (pairExteriorSources (A t) (B t)) K i j*
        normalizedWeights (pairExteriorSources (θ t) (r t)) j/normalizedWeights (pairExteriorSources (θ t) (r t)) i) 0 := by
  classical
  let X := fun t=>pairExteriorSources (A t) (B t)
  let W := fun t=>pairExteriorSources (θ t) (r t)
  let Sc := fun t=>pairExteriorSources (fun i=>w t*α t i) (u t)
  let D := fun t i j=>zeroSelfDeficit (X t) K i j
  let γ := fun t=>normalizedWeights (W t)
  have wp' t (i : Fin (2+h)) : 0<W t i := Fin.addCases (m:=2) (n:=h) (fun i=>by simpa only [W,pairExteriorSources_left] using tp t i) (fun i=>by simpa only [W,pairExteriorSources_right] using rp t i) i
  have sp t (i : Fin (2+h)) : 0<Sc t i := Fin.addCases (m:=2) (n:=h) (fun i=>by simpa only [Sc,pairExteriorSources_left] using mul_pos (wp t) (ap t i)) (fun i=>by simpa only [Sc,pairExteriorSources_right] using up t i) i
  have gm t : 0<finSum (W t) := positive_weight_mass _ (by omega) (wp' t)
  have gEq t i : γ t i*finSum (W t)=W t i :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=gm t;grind only)
  have gp t i : 0<γ t i := by
    have H := mul_pos (wp' t i) (inverse_positive_of_positive _ (gm t))
    dsimp [γ,normalizedWeights]
    grind only
  let g := fun t=>w t*finSum (W t)
  have gP t : 0<g t := mul_pos (wp t) (gm t)
  have sh t i : g t*γ t i=w t*W t i := by have H:=gEq t i;dsimp [g];grind only
  obtain ⟨ell,upp,ell0,upp0,J,Jh⟩ := positive_sequence_family_boxes
    (fun t i=>w t*r t i/u t i) v rL vp
  let L := if ell≤1/2 then ell else 1/2
  let U := upp+2
  have LP : 0<L := by unfold L;split <;> grind only
  have UP : 0<U := by unfold U;grind only
  have Lell : L≤ell := by unfold L;split <;> grind only
  have Lh : L≤1/2 := by unfold L;split <;> grind only
  have boxes t (jt : J≤t) (i : Fin (2+h)) : L*Sc t i≤g t*γ t i ∧ g t*γ t i≤U*Sc t i := by
    rw [sh]
    refine Fin.addCases (m:=2) (n:=h) (fun i=>?_) (fun i=>?_) i
    · simp only [Sc,W,pairExteriorSources_left]
      have P := mul_le_mul_of_nonneg_right Lh (le_of_lt (mul_pos (wp t) (ap t i)))
      have M := mul_le_mul_of_nonneg_left (lo t i) (le_of_lt (wp t))
      have N := mul_le_mul_of_nonneg_left (hi t i) (le_of_lt (wp t))
      have Q := mul_nonneg (le_of_lt upp0) (le_of_lt (mul_pos (wp t) (ap t i)))
      dsimp [U];grind only
    · simp only [Sc,W,pairExteriorSources_right]
      have H := Jh t jt i
      have P := mul_le_mul_of_nonneg_right H.1 (le_of_lt (up t i))
      have Q := mul_le_mul_of_nonneg_right H.2 (le_of_lt (up t i))
      have E : (w t*r t i/u t i)*u t i=w t*r t i :=
        AwgnFieldToolkit.div_mul_cancel (by have H:=up t i;grind only)
      rw [E] at P Q
      have L := mul_le_mul_of_nonneg_right Lell (le_of_lt (up t i))
      have More := mul_nonneg (show (0:R)≤2 by grind only) (le_of_lt (up t i))
      exact ⟨le_trans L P,by dsimp [U];grind only⟩
  have joinCap i j (d0 : i≠j) : ∀ t,dot (X t i) (X t j)≤K := fun t=>cap t i j d0
  have x0 (i j : Fin (2+h)) t : 0≤D t i j := zeroSelfDeficit_nonnegative (X t) K (cap t) i j
  have sl (i : Fin (2+h)) : RealConverges (fun t=>s t/Sc t i) 0 := Fin.addCases (m:=2) (n:=h) (fun i=>by simpa only [Sc,pairExteriorSources_left] using aL i) (fun i=>by simpa only [Sc,pairExteriorSources_right] using bL i) i
  have transfer i j (hc : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→Sc t i*Sc t j*D t i j≤C) :
      RealConverges (fun t=>s t*s t*D t i j*γ t j/γ t i) 0 := by
    obtain ⟨C,C0,N,H⟩ := hc
    exact weighted_deficit_rate_from_comparability s (fun t=>D t i j) (fun t=>Sc t i) (fun t=>Sc t j)
      (fun t=>γ t i) (fun t=>γ t j) g C L U C0 LP UP (x0 i j) (fun t=>sp t i) (fun t=>sp t j)
      (fun t=>gp t i) (fun t=>gp t j) gP (sl i) ⟨N+J,fun t ht=>⟨H t (by omega),(boxes t (by omega) i).1,(boxes t (by omega) j).2⟩⟩
  have left t i : X t (Fin.castAdd h i)=A t i := pairExteriorSources_left _ _ _
  have right t i : X t (Fin.natAdd 2 i)=B t i := pairExteriorSources_right _ _ _
  have aa i j t : D t (Fin.castAdd h i) (Fin.castAdd h j)=zeroSelfDeficit (A t) K i j := by
    unfold D zeroSelfDeficit
    rw [left,left]
    by_cases H : i=j
    · subst j;simp
    · have E : Fin.castAdd h i≠Fin.castAdd h j := fun e=>H (Fin.ext (congrArg (fun z : Fin (2+h)=>z.val) e))
      rw [ite_eq_right H,ite_eq_right E]
  have bbD i j t : D t (Fin.natAdd 2 i) (Fin.natAdd 2 j)=zeroSelfDeficit (B t) K i j := by
    unfold D zeroSelfDeficit
    rw [right,right]
    by_cases H : i=j
    · subst j;simp
    · have E : Fin.natAdd 2 i≠Fin.natAdd 2 j := fun e=>H (Fin.ext (by have Q := congrArg (fun z : Fin (2+h)=>z.val) e;change 2+i.val=2+j.val at Q;omega))
      rw [ite_eq_right H,ite_eq_right E]
  have crossD i j t : D t (Fin.castAdd h i) (Fin.natAdd 2 j)=K-dot (A t i) (B t j) := by
    unfold D zeroSelfDeficit
    rw [left,right]
    have E : Fin.castAdd h i≠Fin.natAdd 2 j := by intro H;have h:=congrArg (fun z : Fin (2+h)=>z.val) H;change i.val=2+j.val at h;omega
    rw [ite_eq_right E]
  have sym t i j : D t i j=D t j i := by
    unfold D zeroSelfDeficit
    by_cases e : i=j
    · subst j;rfl
    · rw [ite_eq_right e,ite_eq_right (Ne.symm e),dot_comm]
  intro i j
  refine Fin.addCases (m:=2) (n:=h) (fun i=>?_) (fun i=>?_) i <;> refine Fin.addCases (m:=2) (n:=h) (fun j=>?_) (fun j=>?_) j
  · have z i j : ∀ t,i≠j→dot (A t i) (A t j)≤K := fun t hn=>by
      have H := cap t (Fin.castAdd h i) (Fin.castAdd h j) (fun e=>hn (Fin.ext (congrArg (fun z : Fin (2+h)=>z.val) e)))
      simpa only [pairExteriorSources_left] using H
    have H := limit_mul _ _ _ _ (limit_const (4*(K+1))) old
    rw [AwgnFieldToolkit.mul_zero] at H
    apply general_limit_nonnegative_under_eventual_envelope _ _ H
    refine ⟨0,fun t _=>?_⟩
    have P := general_primary_pair_deficit_cost_bound (A t) (α t) (θ t) (s t) (LA t) K
      (s0 t) K0 (la0 t) (ap t) (tp t) (lo t) (hi t) (bal t) (fun i j=>z i j t) i j
    have J₁ : γ t (Fin.castAdd h i)*finSum (W t)=θ t i := by simpa only [W,pairExteriorSources_left] using gEq t (Fin.castAdd h i)
    have J₂ : γ t (Fin.castAdd h j)*finSum (W t)=θ t j := by simpa only [W,pairExteriorSources_left] using gEq t (Fin.castAdd h j)
    have E : γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i)=θ t j/θ t i := by
      apply AwgnFieldToolkit.le_antisymm
      all_goals apply positive_scale_le_cancel (tp t i)
      all_goals
        have C : (γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i))*γ t (Fin.castAdd h i)=γ t (Fin.castAdd h j) :=
          AwgnFieldToolkit.div_mul_cancel (by have H:=gp t (Fin.castAdd h i);grind only)
        have D : (θ t j/θ t i)*θ t i=θ t j :=
          AwgnFieldToolkit.div_mul_cancel (by have H:=tp t i;grind only)
        have EE : (γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i))*θ t i=θ t j := by
          rw [←J₁,←Lean.Grind.Semiring.mul_assoc,C,J₂]
        grind only
    change 0≤s t*s t*D t (Fin.castAdd h i) (Fin.castAdd h j)*γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i) ∧ s t*s t*D t (Fin.castAdd h i) (Fin.castAdd h j)*γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i)≤_
    rw [aa]
    have e : s t*s t*zeroSelfDeficit (A t) K i j*γ t (Fin.castAdd h j)/γ t (Fin.castAdd h i)=
       s t*s t*zeroSelfDeficit (A t) K i j*θ t j/θ t i := by
      change _ = _
      grind only
    rw [e]
    exact P
  · apply transfer
    obtain ⟨C,C0,N,H⟩ := ab i j
    exact ⟨C,C0,N,fun t ht=>by rw [crossD];simpa only [Sc,pairExteriorSources_left,pairExteriorSources_right,Lean.Grind.Semiring.mul_assoc] using H t ht⟩
  · apply transfer
    obtain ⟨C,C0,N,H⟩ := ab j i
    exact ⟨C,C0,N,fun t ht=>by
      rw [sym,crossD]
      have P := H t ht
      simp only [Sc,pairExteriorSources_left,pairExteriorSources_right]
      grind only⟩
  · apply transfer
    obtain ⟨C,C0,N,H⟩ := bb i j
    exact ⟨C,C0,N,fun t ht=>by rw [bbD];simpa only [Sc,pairExteriorSources_right] using H t ht⟩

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
