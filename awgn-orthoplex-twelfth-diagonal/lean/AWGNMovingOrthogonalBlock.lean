import AWGNFifthHeavyResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent dot dot_comm dot_coordinates finSum_zero)
open AwgnFieldToolkit (zero_mul mul_zero)

theorem independent_prefix_rows {m d : Nat} (A : Fin (m+1)→Fin d→R)
    (h : CoordinateIndependent A) :
    CoordinateIndependent (fun i : Fin m=>A (Fin.castAdd 1 i)) := by
  intro c H i
  let ca := Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=>0)
  have D j : coordinates A ca j=0 := by
    change coordinates A (Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=>0)) j=0
    rw [append_last_coordinates]
    change coordinates (fun i : Fin m=>A (Fin.castAdd 1 i)) c j+
      0*A (Fin.natAdd m (0:Fin 1)) j=0
    have HH : coordinates (fun i : Fin m=>A (Fin.castAdd 1 i)) c j=0 := H j
    rw [HH]
    grind
  simpa only [ca,Fin.addCases_left] using h ca D (Fin.castAdd 1 i)

theorem independent_last_residual_positive {m d : Nat} (A : Fin (m+1)→Fin d→R)
    (h : CoordinateIndependent A) :
    let P := fun i : Fin m=>A (Fin.castAdd 1 i)
    let a := A (Fin.natAdd m (0:Fin 1))
    let z := orthogonalResidual P (independent_prefix_rows A h) a
    0<dot z z := by
  intro P a z
  have zn := AwgnFieldProjection.dot_self_nonneg z
  by_cases Z : dot z z=0
  · have zk := AwgnFieldProjection.dot_self_eq_zero z Z
    let c := projectionCoefficients P (independent_prefix_rows A h) a
    let ca := Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=> -1)
    have D j : coordinates A ca j=0 := by
      have eq := zk j
      change a j-coordinates P c j=0 at eq
      change coordinates A (Fin.addCases (motive:=fun _=>R) c (fun _ : Fin 1=> -1)) j=0
      rw [append_last_coordinates]
      change coordinates P c j+(-1:R)*a j=0
      grind only
    have bad : (-1:R)=0 := by
      simpa only [ca,Fin.addCases_right] using h ca D (Fin.natAdd m (0:Fin 1))
    grind only
  · grind only

/-- Continuous Gram–Schmidt without square roots: the rows are orthogonal
on a tail, and their coefficient matrix in the input rows converges.
Limiting squared norms are strictly positive. -/
theorem moving_orthogonal_rows_from_independent_limit {m d : Nat}
    (A : Nat→Fin m→Fin d→R) (A0 : Fin m→Fin d→R)
    (hI : CoordinateIndependent A0)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j)) :
    ∃ (c : Nat→Fin m→Fin m→R) (c0 : Fin m→Fin m→R),
      (∀ i j,RealConverges (fun t=>c t i j) (c0 i j)) ∧
      (∀ i,0<dot (coordinates A0 (c0 i)) (coordinates A0 (c0 i))) ∧
      ∃ N,∀ t,N≤t→∀ i j,i≠j→dot (coordinates (A t) (c t i)) (coordinates (A t) (c t j))=0 := by
  induction m with
  | zero => exact ⟨fun _ i=>Fin.elim0 i,fun i=>Fin.elim0 i,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,0,fun _ _ i=>Fin.elim0 i⟩
  | succ m ih =>
    let P := fun t (i : Fin m)=>A t (Fin.castAdd 1 i)
    let P0 := fun (i : Fin m)=>A0 (Fin.castAdd 1 i)
    let a := fun t=>A t (Fin.natAdd m (0:Fin 1))
    let a0 := A0 (Fin.natAdd m (0:Fin 1))
    have hP0 : CoordinateIndependent P0 := independent_prefix_rows A0 hI
    have hP i j : RealConverges (fun t=>P t i j) (P0 i j) := hA _ j
    have ha j : RealConverges (fun t=>a t j) (a0 j) := hA _ j
    obtain ⟨c,c0,hc,hpos,N,hOrth⟩ := ih P P0 hP0 hP
    let b := movingCoefficients P a
    let b0 := projectionCoefficients P0 hP0 a0
    have hb i := moving_coefficients_limit P P0 a a0 hP0 hP ha i
    let z := movingResidual P a
    let z0 := orthogonalResidual P0 hP0 a0
    obtain ⟨M,no⟩ := moving_residual_eventually_orthogonal P P0 hP0 hP
    let ext (u : Fin m→R) (s : R) : Fin (m+1)→R :=
      Fin.addCases (motive:=fun _=>R) u (fun _ : Fin 1=>s)
    let C := fun t=>Fin.addCases (motive:=fun _=>Fin (m+1)→R)
      (fun i=>ext (c t i) 0) (fun _ : Fin 1=>ext (fun i=> -b t i) 1)
    let C0 := Fin.addCases (motive:=fun _=>Fin (m+1)→R)
      (fun i=>ext (c0 i) 0) (fun _ : Fin 1=>ext (fun i=> -b0 i) 1)
    have Ec (Z : Fin (m+1)→Fin d→R) (u : Fin m→R) :
        coordinates Z (ext u 0)=coordinates (fun i : Fin m=>Z (Fin.castAdd 1 i)) u := by
      funext j
      change coordinates Z (Fin.addCases (motive:=fun _=>R) u (fun _ : Fin 1=>0)) j=_
      rw [append_last_coordinates,zero_mul,AwgnFieldToolkit.add_zero]
    have Ez (Z : Fin (m+1)→Fin d→R) (u : Fin m→R) :
        coordinates Z (ext (fun i=> -u i) 1)=fun j=>
          Z (Fin.natAdd m (0:Fin 1)) j-coordinates (fun i : Fin m=>Z (Fin.castAdd 1 i)) u j := by
      funext j
      change coordinates Z (Fin.addCases (motive:=fun _=>R) (fun i=> -u i) (fun _ : Fin 1=>1)) j=_
      rw [append_last_coordinates,coordinates_negative_real]
      grind only
    have left t (i : Fin m) :
        coordinates (A t) (C t (Fin.castAdd 1 i))=coordinates (P t) (c t i) := by
      simpa only [C,Fin.addCases_left] using Ec (A t) (c t i)
    have right t (i : Fin 1) :
        coordinates (A t) (C t (Fin.natAdd m i))=z t := by
      simpa only [C,Fin.addCases_right] using (Ez (A t) (b t)).trans (show _=z t by rfl)
    have cross t (hM : M≤t) (i : Fin m) : dot (coordinates (P t) (c t i)) (z t)=0 := by
      rw [dot_comm,dot_coordinates]
      have Q (l : Fin m) : dot (z t) (P t l)=0 := by
        rw [dot_comm]
        exact no t hM a l
      simp only [Q,mul_zero,finSum_zero]
    refine ⟨C,C0,?_,?_,N+M,?_⟩
    · intro i j
      refine Fin.addCases (fun l=>?_) (fun l=>?_) i <;>
        refine Fin.addCases (fun k=>?_) (fun k=>?_) j
      · simpa only [C,C0,ext,Fin.addCases_left] using hc l k
      · simpa only [C,C0,ext,Fin.addCases_left,Fin.addCases_right] using limit_const (0:R)
      · simpa only [C,C0,ext,Fin.addCases_left,Fin.addCases_right] using limit_neg _ _ (hb k)
      · simpa only [C,C0,ext,Fin.addCases_right] using limit_const (1:R)
    · intro i
      refine Fin.addCases (fun l=>?_) (fun l=>?_) i
      · simp only [C0,Fin.addCases_left,Ec]
        exact hpos l
      · simp only [C0,Fin.addCases_right,Ez]
        change 0<dot z0 z0
        exact independent_last_residual_positive A0 hI
    · intro t hNM i j
      refine Fin.addCases (motive:=fun i=>i≠j→dot (coordinates (A t) (C t i)) (coordinates (A t) (C t j))=0) (fun l=>?_) (fun l=>?_) i
      · refine Fin.addCases (motive:=fun j=>Fin.castAdd 1 l≠j→dot (coordinates (A t) (C t (Fin.castAdd 1 l))) (coordinates (A t) (C t j))=0) (fun k ne=>?_) (fun k _=>?_) j
        · rw [left,left]
          exact hOrth t (by omega) l k (fun E=>ne (congrArg (Fin.castAdd 1) E))
        · rw [left,right]
          exact cross t (by omega) l
      · refine Fin.addCases (motive:=fun j=>Fin.natAdd m l≠j→dot (coordinates (A t) (C t (Fin.natAdd m l))) (coordinates (A t) (C t j))=0) (fun k _=>?_) (fun k ne=>?_) j
        · rw [right,left,dot_comm]
          exact cross t (by omega) k
        · exact False.elim (ne (congrArg (Fin.natAdd m) (by omega)))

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
