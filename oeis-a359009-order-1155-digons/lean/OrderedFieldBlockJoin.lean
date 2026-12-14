import OrderedFieldBlockWeights

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem fold_add_seed (L : List F) (z : F) :
    L.foldr (· + ·) z = L.foldr (· + ·) 0 + z := by
  induction L with
  | nil => simp [AwgnFieldToolkit.zero_add]
  | cons a L ih =>
    simp only [List.foldr_cons,ih]
    grind

theorem finSum_partition {m k : Nat} (a : Fin (m+k)→F) :
    finSum a=finSum (fun i : Fin m=>a (Fin.castAdd k i))+
      finSum (fun j : Fin k=>a (Fin.natAdd m j)) := by
  unfold finSum
  rw [List.ofFn_add,List.foldr_append,fold_add_seed]
  rfl

def joinVectors {m k d : Nat} (V : Fin m→Fin d→F) (W : Fin k→Fin d→F) :
    Fin (m+k)→Fin d→F := Fin.addCases V W

theorem join_coordinates {m k d : Nat} (V : Fin m→Fin d→F) (W : Fin k→Fin d→F)
    (c : Fin (m+k)→F) (j : Fin d) :
    coordinates (joinVectors V W) c j =
    coordinates V (fun i=>c (Fin.castAdd k i)) j + coordinates W (fun i=>c (Fin.natAdd m i)) j := by
  unfold coordinates joinVectors
  rw [finSum_partition]
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem linear_parts_orthogonal {m k d : Nat} (V : Fin m→Fin d→F) (W : Fin k→Fin d→F)
    (c : Fin m→F) (b : Fin k→F) (ho : ∀ i j, dot (V i) (W j)=0) :
    dot (coordinates V c) (coordinates W b)=0 := by
  rw [dot_coordinates]
  have H : ∀ j, dot (coordinates V c) (W j)=0 := by
    intro j
    rw [dot_comm,dot_coordinates]
    have H0 : ∀ i, dot (W j) (V i)=0 := fun i=>(dot_comm _ _).trans (ho i j)
    simp only [H0,AwgnFieldToolkit.mul_zero,finSum_zero]
  simp only [H,AwgnFieldToolkit.mul_zero,finSum_zero]

theorem independent_orthogonal_join {m k d : Nat} (V : Fin m→Fin d→F) (W : Fin k→Fin d→F)
    (hV : CoordinateIndependent V) (hW : CoordinateIndependent W)
    (ho : ∀ i j, dot (V i) (W j)=0) :
    CoordinateIndependent (joinVectors V W) := by
  intro c hc i
  let cV : Fin m→F := fun a=>c (Fin.castAdd k a)
  let cW : Fin k→F := fun b=>c (Fin.natAdd m b)
  let v := coordinates V cV
  let w := coordinates W cW
  have H : (fun j=>v j+w j)=fun _=>0 := by
    funext j
    have H' := hc j
    change coordinates (joinVectors V W) c j=0 at H'
    rw [join_coordinates] at H'
    exact H'
  have hcros : dot v w=0 := linear_parts_orthogonal V W cV cW ho
  have hcros' : dot w v=0 := (dot_comm _ _).trans hcros
  have hv : dot v v=0 := by
    have E : dot v (fun j=>v j+w j)=0 := by rw [H,dot_zero_right]
    rw [dot_add_right,hcros,AwgnFieldToolkit.add_zero] at E
    exact E
  have hw : dot w w=0 := by
    have E : dot w (fun j=>v j+w j)=0 := by rw [H,dot_zero_right]
    rw [dot_add_right,hcros',AwgnFieldToolkit.zero_add] at E
    exact E
  have hleft : ∀ i, cV i=0 := hV cV (dot_self_eq_zero v hv)
  have hright : ∀ i, cW i=0 := hW cW (dot_self_eq_zero w hw)
  exact Fin.addCases hleft hright i

structure VectorBlock (F : Type) (d : Nat) where
  count : Nat
  vector : Fin count→Fin d→F

def countSites {d : Nat} : List (VectorBlock F d) → Nat
  | [] => 0
  | a::b => a.count+countSites b

def gathered {d : Nat} (L : List (VectorBlock F d)) :
    Fin (countSites L)→Fin d→F :=
  match L with
  | [] => Fin.elim0
  | a::b => joinVectors a.vector (gathered b)

def orthogBlocks {d : Nat} (V W : VectorBlock F d) : Prop :=
  ∀ i j, dot (V.vector i) (W.vector j)=0

theorem orthogonal_to_gathered {d : Nat} (V : VectorBlock F d) (L : List (VectorBlock F d))
    (h : ∀ W∈L, orthogBlocks V W) :
    ∀ i j, dot (V.vector i) (gathered L j)=0 := by
  induction L with
  | nil => intro _ j; exact Fin.elim0 j
  | cons a b ih =>
    intro i j
    change dot (V.vector i) (joinVectors a.vector (gathered b) j)=0
    refine Fin.addCases ?_ (fun z=>?_) j
    · intro z
      simp only [joinVectors,Fin.addCases_left]
      exact h a (by simp) i z
    · simp only [joinVectors,Fin.addCases_right]
      exact ih (fun v hv=>h v (by simp [hv])) i z

theorem independent_gathered {d : Nat} (L : List (VectorBlock F d))
    (hi : ∀ V∈L, CoordinateIndependent V.vector) (ho : L.Pairwise orthogBlocks) :
    CoordinateIndependent (gathered L) := by
  induction L with
  | nil =>
    intro _ _ i
    exact Fin.elim0 i
  | cons a b ih =>
    rw [List.pairwise_cons] at ho
    change CoordinateIndependent (joinVectors a.vector (gathered b))
    apply independent_orthogonal_join
    · exact hi a (by simp)
    · exact ih (fun V hV=>hi V (by simp[hV])) ho.2
    · exact orthogonal_to_gathered a b ho.1

theorem pairwise_orthogonal_blocks_dimension {d : Nat} (L : List (VectorBlock F d))
    (hi : ∀ V∈L, CoordinateIndependent V.vector) (ho : L.Pairwise orthogBlocks) :
    countSites L≤d := ambient_dimension_bound (gathered L) (independent_gathered L hi ho)

end

end AwgnFieldProjection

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
