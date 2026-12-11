import AWGNPlanarFiniteSeparation
import AWGNSelectedPairBounds

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnCompletion (NoMixedOrientation pairScore pairs_rank_one_scores)

theorem planar_fold_add {α : Type} (L : List α) (f g : α→R) :
    (L.map f).foldr (·+·) 0+(L.map g).foldr (·+·) 0=
      (L.map (fun i=>f i+g i)).foldr (·+·) 0 := by
  induction L with
  | nil => simp [AwgnFieldToolkit.zero_add]
  | cons i L ih =>
    simp only [List.map_cons,List.foldr_cons]
    grind

theorem planar_fold_nonneg {α : Type} (L : List α) (f : α→R)
    (H : ∀ i∈L,0≤f i) : 0≤(L.map f).foldr (·+·) 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have A := H i (by simp)
    have B := ih (fun j hj=>H j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.foldr_cons]
    grind

theorem planar_fold_scale {α : Type} (L : List α) (f : α→R) (s : R) :
    (L.map (fun e=>s*f e)).foldr (·+·) 0=s*(L.map f).foldr (·+·) 0 := by
  induction L with
  | nil => simp [AwgnFieldToolkit.mul_zero]
  | cons i L ih =>
    simp only [List.map_cons,List.foldr_cons]
    grind

theorem planar_finite_upper {α : Type} (L : List α) (f : α→R) :
    ∃ C : R, ∀ i∈L,f i≤C := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨C,HC⟩ := ih
    rcases AwgnFieldToolkit.le_total (a:=f i) (b:=C) with A|B
    · refine ⟨C,?_⟩
      intro j jm
      rcases List.mem_cons.mp jm with E|E
      · simpa [E] using A
      · exact HC j E
    · refine ⟨f i,?_⟩
      intro j jm
      rcases List.mem_cons.mp jm with E|E
      · simp [E]
      · exact AwgnFieldToolkit.le_trans (HC j E) B

/-- A closed half-plane admits a nonnegative pair list of size
choose(|L|-1,2), without needing to trim it to a smaller size. -/
theorem planar_halfplane_select {α : Type} (z : α→Point) (L : List α)
    (hn : L.Nodup) (hL : 2≤L.length) (v : Point) (hv : 0<score v v)
    (half : ∀ i∈L,0≤score v (z i)) :
    ∃ P : List (α×α), 2*P.length+(L.length-1)=(L.length-1)*(L.length-1) ∧
      NoMixedOrientation P ∧ (∀ e∈P,e.1≠e.2) ∧
      (∀ e∈P,e.1∈L ∧ e.2∈L) ∧ 0≤planarListSum z P := by
  let u := fun i=>perp v (z i)
  let f := fun e : α×α=>u e.1*u e.2
  let g := fun e : α×α=>score v (z e.1)*score v (z e.2)
  let J := L.flatMap (fun i=>L.map (fun j=>(i,j)))
  obtain ⟨C,HC⟩ := planar_finite_upper J f
  have cap i (im : i∈L) j (jm : j∈L) : u i*u j≤C := by
    apply HC (i,j)
    exact List.mem_flatMap.mpr ⟨i,im,List.mem_map.mpr ⟨j,jm,rfl⟩⟩
  obtain ⟨P,N,mem,dup,B⟩ := pairs_rank_one_scores u (fun i j=>u i*u j) L hn hL 1 C 0 0
    (by grind) (by grind) (by grind)
    (fun i _ j _ _=>by grind) (fun i im j jm _=>cap i im j jm)
  have U : 0≤(P.map f).foldr (·+·) 0 := by
    have E : -((P.length:R)*((0:R)*(2*(C+0))+0))=0 := by grind
    rw [E] at B
    exact B
  have V : 0≤(P.map g).foldr (·+·) 0 := planar_fold_nonneg P g (fun e em=>by
    have M := mem e em
    exact AwgnFieldToolkit.mul_nonneg (half _ M.1) (half _ M.2.1))
  have W := planar_fold_add P f g
  have F : (fun e : α×α=>f e+g e) = (fun e=>score v v*score (z e.1) (z e.2)) := by
    funext e
    exact perpendicular_identity v (z e.1) (z e.2)
  rw [F,planar_fold_scale] at W
  have H : 0≤score v v*planarListSum z P := by
    unfold planarListSum
    grind
  refine ⟨P,N,dup,fun e hm=>(mem e hm).2.2,fun e hm=>⟨(mem e hm).1,(mem e hm).2.1⟩,?_⟩
  apply planar_le_of_pos_mul_right hv
  grind

end AwgnCompletion.PlanarAux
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
