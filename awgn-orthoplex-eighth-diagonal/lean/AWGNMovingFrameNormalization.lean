import AWGNWeightedPhysicalFrameBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

theorem positive_square_limit_root (x : Nat→R) (u : R)
    (hx : ∀ t,0≤x t) (hu : 0<u)
    (h : RealConverges (fun t=>x t*x t) (u*u)) :
    RealConverges x u := by
  intro ε he
  obtain ⟨N,H⟩ := h (ε*u) (AwgnFieldToolkit.mul_pos he hu)
  refine ⟨N,fun t ht=>?_⟩
  have E := H t ht
  have pos : 0≤x t+u := by have H := hx t; grind only
  constructor
  · by_cases ne : x t-u<ε
    · exact ne
    · have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
        (show ε≤x t-u by grind only) pos
      have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt he) (hx t)
      grind only
  · by_cases ne : u-x t<ε
    · exact ne
    · have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
        (show ε≤u-x t by grind only) pos
      have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt he) (hx t)
      grind only

theorem convergent_inverse_of_positive_limit (x : Nat→R) (u : R)
    (hu : 0<u) (h : RealConverges x u) :
    RealConverges (fun t=>1/x t) (1/u) := by
  apply recovery_limit_when_weight_positive x _ u 1 hu h
  intro ε he
  obtain ⟨N,H⟩ := h (u/2) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have J := H t ht
  have ne : x t≠0 := by grind
  have E : (1:R)/x t*x t=1 := AwgnFieldToolkit.div_mul_cancel ne
  constructor <;> grind only

/-- Exact unit normalization preserves the convergent row coefficients.
No assumption on the matrices before the stated tail is required. -/
theorem normalize_moving_frame_rows {a d : Nat}
    (X : Nat→Fin a→Fin d→R) (V : Fin a→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (c : Nat→Fin a→Fin a→R) (c0 : Fin a→Fin a→R)
    (hc : ∀ i j,RealConverges (fun t=>c t i j) (c0 i j))
    (hp : ∀ i,0<dot (coordinates V (c0 i)) (coordinates V (c0 i))) :
    ∃ (g : Nat→Fin a→R) (g0 : Fin a→R),
      (∀ i,RealConverges (fun t=>g t i) (g0 i)) ∧
      (∀ i j, RealConverges (fun t=>g t i*c t i j) (g0 i*c0 i j)) ∧
      ∃ N,∀ t,N≤t→∀ i,
        dot (coordinates (X t) (fun j=>g t i*c t i j))
            (coordinates (X t) (fun j=>g t i*c t i j))=1 := by
  classical
  let z := fun t i=>coordinates (X t) (c t i)
  let z0 := fun i=>coordinates V (c0 i)
  let s := fun t i=>dot (z t i) (z t i)
  let s0 := fun i=>dot (z0 i) (z0 i)
  have hz i := moving_coordinates_limit_aux X V (fun t=>c t i) (c0 i) hX (hc i)
  have hs i : RealConverges (fun t=>s t i) (s0 i) := limit_dot _ _ _ _ (hz i) (hz i)
  let f := fun t i=>nonnegative_real_is_square (s t i) (AwgnFieldProjection.dot_self_nonneg _)
  let f0 := fun i=>nonnegative_real_is_square (s0 i) (AwgnFieldToolkit.le_of_lt (hp i))
  let u := fun t i=>Classical.choose (f t i)
  let u0 := fun i=>Classical.choose (f0 i)
  have uj t i : 0≤u t i ∧ u t i*u t i=s t i := Classical.choose_spec (f t i)
  have uj0 i : 0≤u0 i ∧ u0 i*u0 i=s0 i := Classical.choose_spec (f0 i)
  have up i : 0<u0 i := by
    obtain ⟨P,E⟩ := uj0 i
    have H : 0<s0 i := hp i
    by_cases U : u0 i=0
    · rw [U,AwgnFieldToolkit.zero_mul] at E
      grind only
    · grind only
  have hroot i : RealConverges (fun t=>u t i) (u0 i) := by
    apply positive_square_limit_root _ _ (fun t=>(uj t i).1) (up i)
    simpa only [(uj0 i).2,fun t=>(uj t i).2] using hs i
  let g := fun t i=>1/u t i
  let g0 := fun i=>1/u0 i
  have hg i : RealConverges (fun t=>g t i) (g0 i) :=
    convergent_inverse_of_positive_limit _ _ (up i) (hroot i)
  have tail i : ∃ N,∀ t,N≤t→0<u t i := by
    obtain ⟨N,H⟩ := hroot i (u0 i/2) (by have H:=up i;grind only)
    exact ⟨N,fun t ht=>by have A:=H t ht; have P:=up i; grind only⟩
  obtain ⟨N,H⟩ := general_finite_common_tail (fun t i=>0<u t i) tail
  refine ⟨g,g0,hg,fun i j=>limit_mul _ _ _ _ (hg i) (hc i j),N,fun t ht i=>?_⟩
  rw [AwgnFieldProjection.coordinates_scale,dot_scale_left_real,dot_scale_right_real]
  change g t i*(g t i*s t i)=1
  rw [←(uj t i).2]
  have ne : u t i≠0 := by have A:=H t ht i;grind only
  have Q : g t i*u t i=1 := AwgnFieldToolkit.div_mul_cancel ne
  grind only

/-- The exact unit difference rows are local to a block. They remain
orthogonal to its own affine center, and retain convergent coefficients
for the pairwise frame-score budget. -/
theorem singular_block_moving_unit_frame {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : AwgnFieldProjection.OriginData V L}
    (C : AwgnFieldProjection.IndexedRank V O)
    (B : CentroidBlock m) (bm : B∈centroidBlocks C)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    let D := fun t=>affineDifferences (B.points X t)
    ∃ (c : Nat→Fin B.n→Fin B.n→R) (c0 : Fin B.n→Fin B.n→R),
      (∀ i j,RealConverges (fun t=>c t i j) (c0 i j)) ∧
      ∃ N,∀ t,N≤t→
        (∀ i,dot (coordinates (D t) (c t i)) (coordinates (D t) (c t i))=1) ∧
        (∀ i j,i≠j→dot (coordinates (D t) (c t i)) (coordinates (D t) (c t j))=0) ∧
        (∀ i,dot (coordinates (D t) (c t i)) (B.center X t)=0) := by
  intro D
  let D0 := affineDifferences (fun i=>V (B.ix i))
  have hD i j : RealConverges (fun t=>D t i j) (D0 i j) :=
    limit_sub _ _ _ _ (hX (B.ix i.succ) j) (hX (B.ix 0) j)
  obtain ⟨c,c0,hc,_,hp,J,H⟩ := singular_block_moving_frame C B bm X hX
  obtain ⟨g,g0,_,hcg,N,Ns⟩ := normalize_moving_frame_rows D D0 hD c c0 hc hp
  refine ⟨fun t i j=>g t i*c t i j,fun i j=>g0 i*c0 i j,hcg,J+N,
    fun t ht=>⟨Ns t (by omega),?_,?_⟩⟩
  · intro i j ne
    rw [AwgnFieldProjection.coordinates_scale,AwgnFieldProjection.coordinates_scale,
      dot_scale_left_real,dot_scale_right_real,(H t (by omega)).1 i j ne]
    simp only [AwgnFieldToolkit.mul_zero]
  · intro i
    rw [AwgnFieldProjection.coordinates_scale,dot_scale_left_real,(H t (by omega)).2 i,
      AwgnFieldToolkit.mul_zero]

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
