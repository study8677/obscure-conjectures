import AWGNManyAtomPartialPhysicalCancel
import AWGNIndependentOrthogonalCons
import AWGNRetunedMergeInheritsActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)


def fiveProbeBasis {d : Nat} (q v w z x : Fin d→R) : Fin 5→Fin d→R :=
  Fin.cases (q) (Fin.cases (v) (Fin.cases (w) (Fin.cases (z) ((fun _ : Fin 1=>x)))))

def fiveProbeCover {d : Nat} (q v w z x : Fin d→R) : Fin 5→Fin d→R :=
  Fin.cases (fun j=>q j+v j) (Fin.cases (fun j=>q j+w j) (Fin.cases (fun j=>q j+z j) (Fin.cases (fun j=>q j+x j) ((fun _ : Fin 1=>fun j=>q j+ -v j+ -w j+ -z j+ -x j)))))

theorem five_probe_index_cases (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  have E : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by have h:=i.isLt;omega
  rcases E with e|e|e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e))))

theorem five_probe_coordinates {d : Nat} (q v w z x : Fin d→R) (c : Fin 5→R) (j : Fin d) :
    coordinates (fiveProbeCover q v w z x) c j=
      (c 0+c 1+c 2+c 3+c 4)*q j+(c 0-c 4)*v j+(c 1-c 4)*w j+(c 2-c 4)*z j+(c 3-c 4)*x j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  change c 0*(q j+v j)+(c 1*(q j+w j)+(c 2*(q j+z j)+(c 3*(q j+x j)+c 4*(q j+ -v j+ -w j+ -z j+ -x j))))=_
  grind only

theorem five_probe_independent {d : Nat} (q v w z x : Fin d→R)
    (IND : CoordinateIndependent (fiveProbeBasis q v w z x)) : CoordinateIndependent (fiveProbeCover q v w z x) := by
  intro c zero i
  let a : Fin 5→R := Fin.cases (c 0+c 1+c 2+c 3+c 4) (Fin.cases (c 0-c 4) (Fin.cases (c 1-c 4) (Fin.cases (c 2-c 4) ((fun _ : Fin 1=>c 3-c 4)))))
  have Z l : finSum (fun j=>a j*fiveProbeBasis q v w z x j l)=0 := by
    have H := zero l
    change coordinates (fiveProbeCover q v w z x) c l=0 at H
    rw [five_probe_coordinates] at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (c 0+c 1+c 2+c 3+c 4)*q l+((c 0-c 4)*v l+((c 1-c 4)*w l+((c 2-c 4)*z l+(c 3-c 4)*x l)))=0
    grind only
  have g0 : c 0+c 1+c 2+c 3+c 4=0 := IND a Z 0
  have g1 : c 0-c 4=0 := IND a Z 1
  have g2 : c 1-c 4=0 := IND a Z 2
  have g3 : c 2-c 4=0 := IND a Z 3
  have g4 : c 3-c 4=0 := IND a Z 4

  rcases five_probe_index_cases i with e|e|e|e|e <;> rw [e] <;> grind only

theorem five_probe_balance {d : Nat} (q v w z x : Fin d→R) (c : R) :
    coordinates (fiveProbeCover q v w z x) (fun _=>c/5)=(fun j=>c*q j) := by
  funext j
  rw [five_probe_coordinates]
  have H := div_mul_cancel (a:=c) (show (5:R)≠0 by grind only)
  grind only

theorem five_probe_dot {d : Nat} (q v w z x l : Fin d→R) :
    dot l (fiveProbeCover q v w z x 0)=dot l q+dot l v ∧
    dot l (fiveProbeCover q v w z x 1)=dot l q+dot l w ∧
    dot l (fiveProbeCover q v w z x 2)=dot l q+dot l z ∧
    dot l (fiveProbeCover q v w z x 3)=dot l q+dot l x ∧
    dot l (fiveProbeCover q v w z x 4)=dot l q-dot l v-dot l w-dot l z-dot l x := by
  have neg u : dot l (fun j=> -u j)= -(dot l u) := by
    have e : (fun j=> -u j)=(fun j=>(-1:R)*u j) := by funext j;grind only
    rw [e,dot_scale_right_real];grind only
  refine ⟨?_,?_,?_,?_,?_⟩
  · change dot l (fun j=>q j+v j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+w j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+z j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+x j)=_
    rw [AwgnFieldProjection.dot_add_right]

  · change dot l (fun j=>q j+ -v j+ -w j+ -z j+ -x j)=_
    rw [AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,neg,neg,neg,neg]
    grind only

theorem five_probe_orthogonal_iff {d : Nat} (q v w z x u : Fin d→R) :
    (∀ i,dot (fiveProbeCover q v w z x i) u=0) ↔
    (dot q u=0 ∧ dot v u=0 ∧ dot w u=0 ∧ dot z u=0 ∧ dot x u=0) := by
  constructor
  · intro h
    have p0 := h 0
    have p1 := h 1
    have p2 := h 2
    have p3 := h 3
    have p4 := h 4
    obtain ⟨e0,e1,e2,e3,e4⟩ := five_probe_dot q v w z x u
    rw [dot_comm,e0] at p0
    rw [dot_comm,e1] at p1
    rw [dot_comm,e2] at p2
    rw [dot_comm,e3] at p3
    rw [dot_comm,e4] at p4
    rw [dot_comm q,dot_comm v,dot_comm w,dot_comm z,dot_comm x]
    grind only
  · rintro ⟨eq,ev,ew,ez,ex⟩ i
    obtain ⟨e0,e1,e2,e3,e4⟩ := five_probe_dot q v w z x u
    rw [dot_comm u (fiveProbeCover q v w z x 0)] at e0
    rw [dot_comm u (fiveProbeCover q v w z x 1)] at e1
    rw [dot_comm u (fiveProbeCover q v w z x 2)] at e2
    rw [dot_comm u (fiveProbeCover q v w z x 3)] at e3
    rw [dot_comm u (fiveProbeCover q v w z x 4)] at e4
    rcases five_probe_index_cases i with e|e|e|e|e <;> subst i
    · rw [e0,dot_comm u q,dot_comm u v,eq,ev];grind only
    · rw [e1,dot_comm u q,dot_comm u w,eq,ew];grind only
    · rw [e2,dot_comm u q,dot_comm u z,eq,ez];grind only
    · rw [e3,dot_comm u q,dot_comm u x,eq,ex];grind only
    · rw [e4,dot_comm u q,dot_comm u v,dot_comm u w,dot_comm u z,dot_comm u x,eq,ev,ew,ez,ex];grind only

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
