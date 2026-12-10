import AWGNEighthRegularSpanningSelector
import AWGNMultistageRegularFullHead

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

theorem polar_two_regular_full_or_orthogonal_single_support {n : Nat}
    (Head : Fin n→Fin (n+2)→R) (HI : CoordinateIndependent Head)
    (D : Fin 2→Fin (n+2)→R) (DI : CoordinateIndependent D)
    (DN : ∀ i j,dot (Head i) (D j)=0)
    (doff : ∀ i j,i≠j→dot (D i) (D j)≤0) (dP : ∀ i,0<dot (D i) (D i))
    (c : Fin 2→R) (c0 : ∀ i,0≤c i) (nonempty : ∃ i,0<c i)
    (sep : ∀ i j,c i=0→0<c j→dot (D i) (D j)=0) :
    ((∀ i,0<c i) ∧
      ∀ q : Fin (n+2)→R,(∀ i,dot (Head i) q=0)→(∀ i,0<c i→dot (D i) q=0)→q=(fun _=>0)) ∨
    ∃ i j : Fin 2,i≠j ∧ 0<c i ∧ c j=0 ∧ dot (D i) (D j)=0 ∧
      ∀ q : Fin (n+2)→R,(∀ i,dot (Head i) q=0)→(∀ i,dot (D i) q≤0)→dot (D i) q=0→
        ∃ a:R,0≤a ∧ q=(fun k=> -(a*D j k)) := by
  classical
  by_cases full : ∀ i,0<c i
  · refine Or.inl ⟨full,?_⟩
    intro q qn ort
    exact funext (reblend_full_head_finite_zero rfl Head D DI HI DN q qn (fun i=>ort i (full i)))
  obtain ⟨i,ip⟩ := nonempty
  have J : ∃ j,c j=0 := by
    by_cases J : ∃ j,c j=0
    · exact J
    · refine False.elim (full (fun j=>?_))
      have K := c0 j
      have Q : c j≠0 := fun H=>J ⟨j,H⟩
      grind only
  obtain ⟨j,jz⟩ := J
  have ij : i≠j := by intro H;rw [H,jz] at ip;grind only
  have orth : dot (D i) (D j)=0 := by rw [dot_comm];exact sep _ _ jz ip
  refine Or.inr ⟨i,j,ij,ip,jz,orth,?_⟩
  intro q qn qp qz
  obtain ⟨a,a0,aE,as⟩ := ambient_full_polar_negative_cone Head HI D DI DN doff q qn qp
  have cov k : k=i ∨ k=j := by
    have I := i.isLt
    have J := j.isLt
    have K := k.isLt
    have P : i.val≠j.val := fun E=>ij (Fin.ext E)
    by_cases E : k.val=i.val
    · exact Or.inl (Fin.ext E)
    · exact Or.inr (Fin.ext (by omega))
  have same : (fun l=> -(coordinates D a l))=(fun l=>(-1:R)*coordinates D a l) := by
    funext l
    grind only
  rw [aE,same,dot_scale_right_real,AwgnFieldProjection.dot_coordinates] at qz
  have dotE : (fun k=>a k*dot (D i) (D k))=(fun k=>if k=i then a i*dot (D i) (D i) else 0) := by
    funext k
    rcases cov k with rfl|rfl
    · simp only [ite_true]
    · rw [orth,AwgnFieldToolkit.mul_zero,ite_eq_right (Ne.symm ij)]
  rw [dotE,AwgnFieldProjection.finSum_single] at qz
  have ai : a i=0 := by
    by_cases H : a i=0
    · exact H
    · have ap : 0<a i := by have V:=a0 i;grind only
      have p := mul_pos ap (dP i)
      grind only
  refine ⟨a j,a0 j,?_⟩
  rw [aE]
  funext l
  unfold coordinates
  have elm : (fun k=>a k*D k l)=(fun k=>if k=j then a j*D j l else 0) := by
    funext k
    rcases cov k with rfl|rfl
    · rw [ai,AwgnFieldToolkit.zero_mul,ite_eq_right ij]
    · simp only [ite_true]
  rw [elm,AwgnFieldProjection.finSum_single]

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
