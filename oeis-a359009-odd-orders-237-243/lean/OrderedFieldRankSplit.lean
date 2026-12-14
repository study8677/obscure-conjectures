import OrderedFieldIndexedRank

namespace AwgnFieldProjection
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def IndexedRank.regularBlocks {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→List (VectorBlock F d)
  | .nil => []
  | .cons (.regular B _) rest => B::rest.regularBlocks
  | .cons (.singular ..) rest => rest.regularBlocks

def IndexedRank.singularBlocks {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→List (VectorBlock F d)
  | .nil => []
  | .cons (.regular ..) rest => rest.singularBlocks
  | .cons (.singular (m := n) W _ _ _ _ _ _) rest => ⟨n+1,W⟩::rest.singularBlocks

def IndexedRank.singularTails {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→List (VectorBlock F d)
  | .nil => []
  | .cons (.regular ..) rest => rest.singularTails
  | .cons K@(.singular ..) rest => K.kept::rest.singularTails

def IndexedRank.regularOrigins {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) : OriginData V C.regularBlocks :=
  match C with
  | .nil => .nil
  | .cons (ix := ix) (hx := hx) (.regular ..) rest => .cons ix hx rest.regularOrigins
  | .cons (.singular ..) rest => rest.regularOrigins

def IndexedRank.singularOrigins {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) : OriginData V C.singularBlocks :=
  match C with
  | .nil => .nil
  | .cons (.regular ..) rest => rest.singularOrigins
  | .cons (ix := ix) (hx := hx) (.singular ..) rest => .cons ix hx rest.singularOrigins

def IndexedRank.tailOrigins {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) : OriginData V C.singularTails :=
  match C with
  | .nil => .nil
  | .cons (.regular ..) rest => rest.tailOrigins
  | .cons (ix := ix) (hx := hx) (.singular ..) rest =>
    .cons (fun i=>ix i.succ) (fun i=>hx i.succ) rest.tailOrigins

def IndexedRank.anchors {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→List (Fin m)
  | .nil => []
  | .cons (.regular ..) rest => rest.anchors
  | .cons (ix := ix) (.singular ..) rest => ix 0::rest.anchors

theorem IndexedRank.kept_reorder {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    C.keptBlocks.Perm (C.regularBlocks++C.singularTails) := by
  induction C with
  | nil => exact List.Perm.nil
  | cons K rest ih =>
    cases K with
    | regular B hi => exact List.Perm.cons _ ih
    | singular _ _ _ _ _ _ _ =>
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm

theorem IndexedRank.whole_reorder {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    L.Perm (C.regularBlocks++C.singularBlocks) := by
  induction C with
  | nil => exact List.Perm.nil
  | cons K rest ih =>
    cases K with
    | regular B hi => exact List.Perm.cons _ ih
    | singular _ _ _ _ _ _ _ =>
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm

theorem IndexedRank.anchor_count {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    C.anchors.length=C.singularCount ∧ C.singularBlocks.length=C.singularCount := by
  induction C with
  | nil => exact ⟨rfl,rfl⟩
  | cons K rest ih =>
    cases K with
    | regular B hi =>
      simpa only [IndexedRank.anchors,IndexedRank.singularBlocks,IndexedRank.singularCount,
        BlockRank.rankLost,Nat.zero_add] using ih
    | singular _ _ _ _ _ _ _ =>
      simp only [IndexedRank.anchors,IndexedRank.singularBlocks,IndexedRank.singularCount,
        BlockRank.rankLost,List.length_cons,ih.1,ih.2]
      omega

theorem IndexedRank.singular_site_count {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    countSites C.singularTails+C.singularCount=countSites C.singularBlocks := by
  induction C with
  | nil => rfl
  | cons K rest ih =>
    cases K with
    | regular B hi =>
      simpa only [IndexedRank.singularTails,IndexedRank.singularBlocks,IndexedRank.singularCount,
        BlockRank.rankLost,Nat.zero_add] using ih
    | singular _ _ _ _ _ _ _ =>
      simp only [IndexedRank.singularTails,IndexedRank.singularBlocks,IndexedRank.singularCount,
        BlockRank.rankLost,BlockRank.kept,countSites]
      omega

theorem origin_flatten_commutes_append {m d : Nat} {V : Fin m→Fin d→F}
    {A B : List (VectorBlock F d)} (X : OriginData V A) (Y : OriginData V B) :
    ∃ Z : OriginData V (A++B), Z.flatten=X.flatten++Y.flatten := by
  induction X with
  | nil => exact ⟨Y,rfl⟩
  | cons ix hx rest ih =>
    obtain ⟨Z,hZ⟩ := ih
    exact ⟨.cons ix hx Z,by simp [OriginData.flatten,hZ,List.append_assoc]⟩

theorem IndexedRank.origin_partition {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    O.flatten.Perm (C.regularOrigins.flatten++C.tailOrigins.flatten++C.anchors) := by
  induction C with
  | nil => exact List.Perm.nil
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular B hi =>
      change (List.ofFn ix++rest.flatten).Perm
        ((List.ofFn ix++C.regularOrigins.flatten)++C.tailOrigins.flatten++C.anchors)
      simpa only [List.append_assoc] using ih.append_left (List.ofFn ix)
    | singular V' q hp hm hd hU ht =>
      let xs := C.regularOrigins.flatten
      let ys := C.tailOrigins.flatten
      let zs := C.anchors
      let p := List.ofFn (fun i=>ix i.succ)
      let a := ix 0
      have E : (a::(p++(xs++ys++zs))).Perm (xs++p++ys++a::zs) := by
        have H : (p++(xs++ys++zs)).Perm (xs++p++ys++zs) := by
          simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=p) (l₂:=xs)).append_right (ys++zs)
        exact (List.Perm.cons _ H).trans (by simpa only [List.append_assoc] using
          (List.perm_middle (a:=a) (l₁:=xs++p++ys) (l₂:=zs)).symm)
      have H := (ih.append_left p).cons a
      have X := H.trans E
      change (List.ofFn ix++rest.flatten).Perm ((xs++(p++ys))++a::zs)
      simpa only [List.ofFn_succ,List.cons_append,List.append_assoc,p,a] using X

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
