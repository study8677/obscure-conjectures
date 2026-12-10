import AWGNDualThreeBlockScales
import AWGNMergeCrossedForcing

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel mul_nonneg mul_pos mul_le_mul_of_nonneg_left le_of_lt)

theorem merged_same_scale_tail (s L P : Nat→R) (H c : R)
    (cp : 0<c) (Rr : RealConverges (fun t=>s t*s t*L t*P t) 0) :
    ∃ J,∀ t,J≤t→(H*(s t*s t))*P t*L t≤c := by
  have T := dual_scale_const_limit _ H Rr
  have U : (fun t=>H*(s t*s t*L t*P t))=(fun t=>(H*(s t*s t))*P t*L t) :=
    funext (fun t=>by grind only)
  rw [U] at T
  exact dual_eventually_le_of_zero T cp

theorem merged_cross_scale_tail {m : Nat}
    (s lam mu D : Nat→R) (α : Nat→Fin m→R) (G c : R)
    (cp : 0<c) (lp : ∀ t,0<lam t) (ap : ∀ t i,0<α t i)
    (Rr : ∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) :
    ∃ J,∀ t,J≤t→∀ i,(G*(s t*s t)*D t)*(mu t*s t*D t)≤
      c*(lam t*s t*D t)*(α t i*α t i) ∨ ¬0<s t*D t := by
  have E i := dual_eventually_le_of_zero (dual_scale_const_limit _ G (Rr i)) cp
  obtain ⟨J,hJ⟩ := general_finite_common_tail _ E
  refine ⟨J,fun t ht i=>?_⟩
  by_cases h : 0<s t*D t
  · left
    let u := α t i*α t i
    have up : 0<u := mul_pos (ap t i) (ap t i)
    have ea := div_mul_cancel (a:=s t*s t*D t) (show u≠0 by grind only)
    have eb := div_mul_cancel (a:=mu t) (show lam t≠0 by have H:=lp t;grind only)
    have L := mul_le_mul_of_nonneg_left (hJ t ht i) (le_of_lt (mul_pos h (mul_pos (lp t) up)))
    dsimp only [u] at *
    grind only
  · exact Or.inr h

set_option maxHeartbeats 1700000 in
theorem merged_owned_scale_tail {a b : Nat}
    (s lam mu D PA PB LA LB : Nat→R) (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (H G c : R) (G0 : 0≤G) (cp : 0<c)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (DL : ∃ N,∀ t,N≤t→0<D t)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (bl : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (crossA : ∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0)
    (crossB : ∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) :
    let h := fun t=>H*(s t*s t)
    let g := fun t=>G*(s t*s t)*D t
    let Ma := fun t=>mu t*s t*D t
    let Mb := fun t=>lam t*s t*D t
    ∃ N,∀ t,N≤t→
      0<Ma t ∧ 0<Mb t ∧ 0≤g t ∧ h t*PA t*LA t≤c ∧ h t*PB t*LB t≤c ∧
      (∀ i,g t*Ma t≤c*Mb t*(α t i*α t i)) ∧ (∀ j,g t*Mb t≤c*Ma t*(β t j*β t j)) := by
  intro h g Ma Mb
  obtain ⟨T,Tp⟩ := DL
  obtain ⟨I,AI⟩ := merged_same_scale_tail s LA PA H c cp al
  obtain ⟨J,BJ⟩ := merged_same_scale_tail s LB PB H c cp bl
  obtain ⟨L,AL⟩ := merged_cross_scale_tail s lam mu D α G c cp lp αp crossA
  obtain ⟨M,BM⟩ := merged_cross_scale_tail s mu lam D β G c cp mp βp crossB
  refine ⟨T+I+J+L+M,fun t hT=>?_⟩
  have d := Tp t (by omega)
  have v := mul_pos (sp t) d
  exact ⟨mul_pos (mul_pos (mp t) (sp t)) d,mul_pos (mul_pos (lp t) (sp t)) d,
    mul_nonneg (mul_nonneg G0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))) (le_of_lt d),
    AI t (by omega),BJ t (by omega),
    fun i=>(AL t (by omega) i).resolve_right (fun H=>H v),
    fun j=>(BM t (by omega) j).resolve_right (fun H=>H v)⟩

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
