import AWGNThreeGroupSizedSubtargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnBisection (StrictSteps)

theorem append_guard_reindex {α : Type} {f : Nat} (X : Fin 2→α) (D : α) (Y : Fin f→α)
    (sz : 2+(f+1)=3+f) (u : Fin (2+(f+1))) :
    Fin.addCases (motive:=fun _=>α) X (Fin.cases (motive:=fun _=>α) D Y) u =
      Fin.addCases (motive:=fun _=>α) (Fin.lastCases (motive:=fun _=>α) D X) Y (Fin.cast sz u) := by
  refine Fin.addCases (motive:=fun u=>Fin.addCases (motive:=fun _=>α) X (Fin.cases (motive:=fun _=>α) D Y) u =
    Fin.addCases (motive:=fun _=>α) (Fin.lastCases (motive:=fun _=>α) D X) Y (Fin.cast sz u)) ?_ ?_ u
  · intro a
    have eq : Fin.cast sz (Fin.castAdd (f+1) a)=Fin.castAdd f a.castSucc := Fin.ext rfl
    rw [eq,Fin.addCases_left,Fin.addCases_left,Fin.lastCases_castSucc]
  · intro a
    refine Fin.cases (motive:=fun a=>Fin.addCases (motive:=fun _=>α) X (Fin.cases (motive:=fun _=>α) D Y) (Fin.natAdd 2 a) =
      Fin.addCases (motive:=fun _=>α) (Fin.lastCases (motive:=fun _=>α) D X) Y (Fin.cast sz (Fin.natAdd 2 a))) ?_ ?_ a
    · have eq : Fin.cast sz (Fin.natAdd 2 (0:Fin (f+1)))=Fin.castAdd f (Fin.last 2) := Fin.ext (by simp)
      rw [eq,Fin.addCases_right,Fin.cases_zero,Fin.addCases_left,Fin.lastCases_last]
    · intro b
      have eq : Fin.cast sz (Fin.natAdd 2 b.succ)=Fin.natAdd 3 b := Fin.ext (by simp;omega)
      rw [eq,Fin.addCases_right,Fin.cases_succ,Fin.addCases_right]

set_option maxHeartbeats 9000000 in
theorem append_guard_sized_witness {m d f k : Nat} (ar : Fin 2→Nat)
    (good : CentroidBlock m→Prop) (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m)
    (A : (i : Fin 2)→Fin (ar i+1)→CentroidBlock m) (D : CentroidBlock m)
    (am : ∀ i a,good (A i a)) (dm : good D) (da : ∀ i a,D≠A i a)
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b) (af : ∀ i a b,A i a≠F b) (df : ∀ b,D≠F b)
    (σ : Nat→Nat) (ss : StrictSteps σ) (al : Nat→(i : Fin 2)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤al t i j) (alm : ∀ t i,finSum (al t i)=1)
    (E : HasTargetDotEdges k (fun t=>Fin.addCases
      (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i))
      (Fin.cases (Z (σ t) D) (fun a=>Z (σ t) (F a))))) :
    Nonempty (ThreeGroupSizedSubtargetWitness good Z F k) := by
  let ar' : Fin 3→Nat := Fin.lastCases 0 ar
  let A' : (i : Fin 3)→Fin (ar' i+1)→CentroidBlock m := Fin.lastCases
    (motive:=fun i=>Fin (ar' i+1)→CentroidBlock m)
    (fun _=>D)
    (fun i a=>A i (Fin.cast (by simp only [ar',Fin.lastCases_castSucc]) a))
  let l' : Nat→(i : Fin 3)→Fin (ar' i+1)→R := fun t=>Fin.lastCases
    (motive:=fun i=>Fin (ar' i+1)→R)
    (fun _=>1)
    (fun i a=>al t i (Fin.cast (by simp only [ar',Fin.lastCases_castSucc]) a))
  have late a : A' (Fin.last 2) a=D := by simp only [A',Fin.lastCases_last]
  have early i a : A' i.castSucc a=A i (Fin.cast (by simp only [ar',Fin.lastCases_castSucc]) a) := by
    simp only [A',Fin.lastCases_castSucc]
  have ll t a : l' t (Fin.last 2) a=1 := by simp only [l',Fin.lastCases_last]
  have le t i a : l' t i.castSucc a=al t i (Fin.cast (by simp only [ar',Fin.lastCases_castSucc]) a) := by
    simp only [l',Fin.lastCases_castSucc]
  have ag i : ∀ a,good (A' i a) := Fin.lastCases (motive:=fun i=>∀ a,good (A' i a))
    (fun a=>late a ▸ dm) (fun i a=>early i a ▸ am i _) i
  have af' i : ∀ a b,A' i a≠F b := Fin.lastCases (motive:=fun i=>∀ a b,A' i a≠F b)
    (fun a b=>late a ▸ df b) (fun i a b=>early i a ▸ af i _ b) i
  have aap i j (ne : i≠j) : ∀ a b,A' i a≠A' j b := by
    revert ne
    refine Fin.lastCases (motive:=fun i=>i≠j→∀ a b,A' i a≠A' j b) ?_ ?_ i
    · refine Fin.lastCases (motive:=fun j=>Fin.last 2≠j→∀ a b,A' (Fin.last 2) a≠A' j b) ?_ ?_ j
      · exact fun e=>(e rfl).elim
      · intro j _ a b;rw [late,early];exact da _ _
    · intro i
      refine Fin.lastCases (motive:=fun j=>i.castSucc≠j→∀ a b,A' i.castSucc a≠A' j b) ?_ ?_ j
      · intro _ a b;rw [late,early];exact Ne.symm (da _ _)
      · intro j neq a b
        rw [early,early]
        exact aa i j (fun e=>neq (congrArg Fin.castSucc e)) _ _
  have lp t i : ∀ a,0≤l' t i a := Fin.lastCases (motive:=fun i=>∀ a,0≤l' t i a)
    (fun a=>by rw [ll];grind only) (fun i a=>le t i a ▸ ap t i _) i
  have lm t i : finSum (l' t i)=1 := by
    refine Fin.lastCases (motive:=fun i=>finSum (l' t i)=1) ?_ ?_ i
    · have sz : ar' (Fin.last 2)+1=1 := by simp only [ar',Fin.lastCases_last,Nat.zero_add]
      rw [←cast_fin_sum sz.symm (l' t (Fin.last 2)),AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,ll]
    · intro j
      have sz : ar' j.castSucc+1=ar j+1 := by simp only [ar',Fin.lastCases_castSucc]
      have eq : (l' t j.castSucc)=(fun a=>al t j (Fin.cast sz a)) := funext (le t j)
      rw [eq,cast_fin_sum]
      exact alm t j
  have ve t : (fun i=>coordinates (fun a=>Z (σ t) (A' i a)) (l' t i)) =
      Fin.lastCases (Z (σ t) D) (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i)) := by
    funext i
    refine Fin.lastCases (motive:=fun i=>coordinates (fun a=>Z (σ t) (A' i a)) (l' t i) =
      Fin.lastCases (Z (σ t) D) (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i)) i) ?_ ?_ i
    · rw [Fin.lastCases_last]
      funext j
      change finSum (fun a=>l' t (Fin.last 2) a*Z (σ t) (A' (Fin.last 2) a) j)=_
      have sz : ar' (Fin.last 2)+1=1 := by simp only [ar',Fin.lastCases_last,Nat.zero_add]
      rw [←cast_fin_sum sz.symm,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,ll,late,Lean.Grind.Semiring.one_mul]
    · intro i
      rw [Fin.lastCases_castSucc]
      funext j
      change finSum (fun a=>l' t i.castSucc a*Z (σ t) (A' i.castSucc a) j)=_
      have sz : ar' i.castSucc+1=ar i+1 := by simp only [ar',Fin.lastCases_castSucc]
      have eq : (fun a=>l' t i.castSucc a*Z (σ t) (A' i.castSucc a) j)=
          (fun a=>al t i (Fin.cast sz a)*Z (σ t) (A i (Fin.cast sz a)) j) := by
        funext a;rw [le,early]
      rw [eq]
      exact cast_fin_sum sz (fun a=>al t i a*Z (σ t) (A i a) j)
  let X : Nat→Fin (3+f)→Fin d→R := fun t=>Fin.addCases
    (fun i=>coordinates (fun a=>Z (σ t) (A' i a)) (l' t i)) (fun j=>Z (σ t) (F j))
  have sz : 2+(f+1)=3+f := by omega
  have eq : (fun t i=>X t (Fin.cast sz i))=
      (fun t=>Fin.addCases (fun i=>coordinates (fun a=>Z (σ t) (A i a)) (al t i))
        (Fin.cases (Z (σ t) D) (fun i=>Z (σ t) (F i)))) := by
    funext t i
    simpa only [X,ve] using (append_guard_reindex _ _ _ sz i).symm
  exact ⟨⟨σ,ss,ar',A',ag,aap,af',l',lp,lm,(target_edges_cardinality_cast sz X).mp (eq.symm ▸ E)⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
