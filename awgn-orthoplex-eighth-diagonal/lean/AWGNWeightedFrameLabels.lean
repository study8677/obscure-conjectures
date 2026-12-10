import AWGNFrameCoefficientBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData countSites orthogBlocks dot coordinates CoordinateIndependent)

abbrev CentroidRow (m : Nat) := Σ B : CentroidBlock m, Fin B.n

def centroid_row_labels {m : Nat} (L : List (CentroidBlock m)) : List (CentroidRow m) :=
  L.flatMap (fun B=>List.ofFn (fun i=>⟨B,i⟩))

theorem centroid_row_labels_count {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) :
    (centroid_row_labels (centroidBlocks C)).length=countSites C.singularTails := by
  induction C with
  | nil => rfl
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular => exact ih
    | @singular n U q qp qm qd qu qt =>
      change (List.ofFn (fun i : Fin n=>(⟨(⟨n,ix,q⟩ : CentroidBlock m),i⟩ : CentroidRow m)) ++
        centroid_row_labels (centroidBlocks C)).length= n+countSites C.singularTails
      simp only [List.length_append,List.length_ofFn,ih]

theorem centroid_row_labels_mem_iff {m : Nat} (L : List (CentroidBlock m)) (s : CentroidRow m) :
    s∈centroid_row_labels L ↔ s.1∈L := by
  constructor
  · intro h
    obtain ⟨B,bm,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    have eq : B=s.1 := congrArg Sigma.fst hi
    rwa [←eq]
  · intro h
    exact List.mem_flatMap.mpr ⟨s.1,h,List.mem_ofFn.mpr ⟨s.2,by cases s; rfl⟩⟩

theorem centroid_row_labels_nodup {m : Nat} (L : List (CentroidBlock m)) (hn : L.Nodup) :
    (centroid_row_labels L).Nodup := by
  unfold centroid_row_labels
  apply List.pairwise_flatMap.mpr
  constructor
  · intro B _
    apply List.pairwise_iff_getElem.mpr
    intro i j il jl ij E
    simp only [List.getElem_ofFn] at E
    cases E
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j il jl ij a am b bm eq
    obtain ⟨u,hu⟩ := List.mem_ofFn.mp am
    obtain ⟨v,hv⟩ := List.mem_ofFn.mp bm
    have D := congrArg Sigma.fst (hu.trans (eq.trans hv.symm))
    exact (List.pairwise_iff_getElem.mp hn i j il jl ij) D

theorem centroid_labels_same_owner_different_axis {m : Nat}
    {L : List (CentroidRow m)} (hn : L.Nodup) (i j : Fin L.length) (ne : i≠j)
    (e : (L.get i).1=(L.get j).1) :
    Fin.cast (congrArg CentroidBlock.n e) (L.get i).2 ≠ (L.get j).2 := by
  intro Q
  apply ne
  apply nodup_list_get_inj hn i j
  generalize A : L.get i=a at e Q ⊢
  generalize B : L.get j=b at e Q ⊢
  rcases a with ⟨x,u⟩
  rcases b with ⟨y,v⟩
  change x=y at e
  subst y
  change u=v at Q
  subst v
  rfl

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
