import AWGNNonacutePositiveDependenceSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 11000000 in
theorem dependent_joint_of_two_independent_guard_extensions {b d : Nat}
    (X : Fin 2→Fin d→R) (D : Fin b→Fin d→R)
    (ind : ∀ i,CoordinateIndependent (joinVectors (fun _ : Fin 1=>X i) D))
    (off : ∀ i j,i≠j→dot ((joinVectors X D) i) ((joinVectors X D) j)≤0)
    (dep : ¬CoordinateIndependent (joinVectors X D)) :
    ∃ c : Fin (2+b)→R,(∀ i,0≤c i) ∧ (∀ i,0<c (Fin.castAdd b i)) ∧
      coordinates (joinVectors X D) c=(fun _=>0) ∧
      (∀ i j,c i=0→0<c j→dot ((joinVectors X D) i) ((joinVectors X D) j)=0) ∧
      ∀ x:Fin d→R,(∀ i,dot ((joinVectors X D) i) x≤0)→
        ∀ i,0<c i→dot ((joinVectors X D) i) x=0 := by
  obtain ⟨c,c0,cp,cz,sep,perp⟩ := dependent_nonacute_has_positive_support _ off dep
  let p := fun i=>c (Fin.castAdd b i)
  let g := fun i=>c (Fin.natAdd 2 i)
  have split k : p 0*X 0 k+p 1*X 1 k+coordinates D g k=0 := by
    have E := congrFun cz k
    change finSum (fun i=>c i*(joinVectors X D) i k)=0 at E
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=b)] at E
    simp only [joinVectors,Fin.addCases_left,Fin.addCases_right] at E
    change finSum (fun i=>p i*X i k)+coordinates D g k=0 at E
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
    exact E
  have vanish (i : Fin 2) (z : p i=0) : False := by
    let j := other_polar_label i
    let v : Fin (1+b)→R := Fin.addCases (fun _ : Fin 1=>p j) g
    have e k : p j*X j k+coordinates D g k=0 := by
      have C := split k
      have E : i=0∨i=1 := two_polar_label_covers (0:Fin 2) i
      rcases E with e|e
      · have j1 : j=1 := by rw [show j=other_polar_label i from rfl,e];rfl
        rw [e] at z
        rw [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at C
        rw [j1]
        exact C
      · have j0 : j=0 := by rw [show j=other_polar_label i from rfl,e];rfl
        rw [e] at z
        rw [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at C
        rw [j0]
        exact C
    have C k : finSum (fun i=>v i*(joinVectors (fun _ : Fin 1=>X j) D) i k)=0 := by
      rw [AwgnFieldProjection.finSum_partition (m:=1) (k:=b)]
      simp only [v,joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      exact e k
    have zero := ind j v C
    have pj : p j=0 := by simpa only [v,Fin.addCases_left] using zero (Fin.castAdd b (0:Fin 1))
    have gd k : g k=0 := by simpa only [v,Fin.addCases_right] using zero (Fin.natAdd 1 k)
    have all k : c k=0 := Fin.addCases (motive:=fun k=>c k=0)
      (fun k=>by
        change p k=0
        rcases two_polar_label_covers i k with h|h
        · rwa [h]
        · rw [h];exact pj)
      gd k
    obtain ⟨k,p0⟩ := cp
    rw [all k] at p0
    grind only
  refine ⟨c,c0,?_,cz,sep,perp⟩
  intro i
  have H := c0 (Fin.castAdd b i)
  have N : p i≠0 := fun h=>vanish i h
  change 0≤p i at H
  change 0<p i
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
