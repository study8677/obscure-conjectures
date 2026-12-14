import AWGNActualNormalBranch
import AWGNBlockSimplex

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank VectorBlock finSum finSum_succ coordinates coordinates_scale)
local notation "R" => RatCompletion

noncomputable def singularAssignments {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L} :
    (C : IndexedRank V O)→(Fin C.singularCount→R)→List (Fin m × R)
  | .nil, _ => []
  | .cons (.regular ..) tail, h =>
    singularAssignments tail (fun i=>h (Fin.cast (Nat.zero_add _).symm i))
  | .cons (ix := ix) (.singular _ q _ _ _ _ _) tail, h =>
    List.ofFn (fun i=>(ix i, h (0:Fin (1+tail.singularCount))*q i)) ++ singularAssignments tail (fun i=>h (Fin.natAdd 1 i))

theorem assignments_origins {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (h : Fin C.singularCount→R) :
    (singularAssignments C h).map Prod.fst=C.singularOrigins.flatten := by
  induction C with
  | nil => rfl
  | cons K tail ih =>
    cases K with
    | regular => exact ih _
    | singular => simp only [singularAssignments,List.map_append,List.map_ofFn,Function.comp_def,
        OriginData.flatten,IndexedRank.singularOrigins,ih]

theorem fold_add_append_real (L M : List R) :
    (L++M).foldr (·+·) 0=L.foldr (·+·) 0+M.foldr (·+·) 0 := by
  induction L with
  | nil => simp only [List.nil_append,List.foldr_nil,AwgnFieldToolkit.zero_add]
  | cons a L ih => simp only [List.cons_append,List.foldr_cons,ih];grind

theorem finSum_cast_real {n k : Nat} (e : n=k) (f : Fin k→R) :
    finSum (fun i=>f (Fin.cast e i))=finSum f := by
  subst k
  rfl

theorem assignments_sum {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (h : Fin C.singularCount→R) :
    ((singularAssignments C h).map Prod.snd).foldr (·+·) 0=finSum h := by
  induction C with
  | nil => rfl
  | cons K tail ih =>
    cases K with
    | regular =>
      rw [singularAssignments,ih]
      exact finSum_cast_real (Nat.zero_add _).symm h
    | @singular n U q hpos hmass hdep huniq htail =>
      simp only [singularAssignments,List.map_append,fold_add_append_real,ih,List.map_ofFn,Function.comp_def]
      have HQ : (List.ofFn (fun i=>h (0:Fin (1+tail.singularCount))*q i)).foldr (·+·) 0=h (0:Fin (1+tail.singularCount)) := by
        change finSum (fun i=>h (0:Fin (1+tail.singularCount))*q i)=h (0:Fin (1+tail.singularCount))
        rw [AwgnFieldProjection.finSum_scale,hmass]
        grind
      rw [HQ]
      have E : finSum h = h (0:Fin (1+tail.singularCount)) + finSum (fun i=>h (Fin.natAdd 1 i)) := by
        change finSum (n:=1+tail.singularCount) h = _
        have H := AwgnFieldProjection.finSum_partition (m:=1) (k:=tail.singularCount) h
        rw [finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
        exact H
      exact E.symm

theorem assignments_dependency {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (h : Fin C.singularCount→R) (j : Fin d) :
    ((singularAssignments C h).map (fun e=>e.2*V e.1 j)).foldr (·+·) 0=0 := by
  induction C with
  | nil => rfl
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular => exact ih _
    | @singular n U q hp hm hd hu ht =>
      simp only [singularAssignments,List.map_append,fold_add_append_real,ih,List.map_ofFn,
        Function.comp_def,AwgnFieldToolkit.add_zero]
      have hx' i : U i=V (ix i) := hx i
      change finSum (fun i=>(h (0:Fin (1+C.singularCount))*q i)*V (ix i) j)=0
      simp only [←hx']
      change coordinates U (fun i=>h (0:Fin (1+C.singularCount))*q i) j=0
      have HH (a : R) : coordinates U (fun i=>a*q i) j=0 := by
        rw [coordinates_scale]
        change a*coordinates U q j=0
        rw [hd,AwgnFieldToolkit.mul_zero]
      exact HH _

def IndexedLookup {m : Nat} (entries : List (Fin m × R)) (i : Fin m) : R :=
  match entries with
  | [] => 0
  | e::tail => if e.1=i then e.2 else IndexedLookup tail i

theorem indexed_lookup_exact {m : Nat} (E : List (Fin m × R))
    (hn : (E.map Prod.fst).Nodup) (e : Fin m × R) (he : e∈E) :
    IndexedLookup E e.1=e.2 := by
  induction E with
  | nil => simp at he
  | cons a L ih =>
    have H := List.nodup_cons.mp hn
    rcases List.mem_cons.mp he with eq | rest
    · subst e
      simp [IndexedLookup]
    · have hn' : a.1≠e.1 := by
        intro eq
        apply H.1
        exact List.mem_map.mpr ⟨e,rest,eq.symm⟩
      rw [IndexedLookup,ite_eq_right hn']
      exact ih H.2 rest

theorem lookup_map_agrees {m : Nat} (E : List (Fin m × R)) (hn : (E.map Prod.fst).Nodup)
    (F : Fin m→R→R) :
    (E.map Prod.fst).map (fun i=>F i (IndexedLookup E i)) = E.map (fun e=>F e.1 e.2) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  change F e.1 (IndexedLookup E e.1)=F e.1 e.2
  rw [indexed_lookup_exact E hn e he]

noncomputable def simplexLimitRow {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (j : Fin C.singularCount) : Fin m→R :=
  IndexedLookup (singularAssignments C (fun a=>blockSimplex a j))

theorem simplex_limit_row_relation {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hn : C.singularOrigins.flatten.Nodup)
    (j : Fin C.singularCount) :
    (C.singularOrigins.flatten.map (simplexLimitRow C j)).foldr (·+·) 0=0 ∧
    ∀ i,(C.singularOrigins.flatten.map (fun a=>simplexLimitRow C j a*V a i)).foldr (·+·) 0=0 := by
  let h : Fin C.singularCount→R := fun a=>blockSimplex a j
  let E := singularAssignments C h
  have Eo : E.map Prod.fst=C.singularOrigins.flatten := assignments_origins C h
  have En : (E.map Prod.fst).Nodup := Eo.symm ▸ hn
  rw [←Eo]
  constructor
  · change ((E.map Prod.fst).map (fun i=>IndexedLookup E i)).foldr (·+·) 0=0
    rw [lookup_map_agrees E En (fun _ v=>v)]
    exact (assignments_sum C h).trans (simplex_sum j)
  · intro i
    change ((E.map Prod.fst).map (fun a=>IndexedLookup E a*V a i)).foldr (·+·) 0=0
    rw [lookup_map_agrees E En (fun a v=>v*V a i)]
    exact assignments_dependency C h i

theorem actual_first_branch_simplex_lift {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hL : AwgnFieldProjection.countSites L=d+k) (hK : C.singularCount=k) (hk : 0<k)
    (ho : L.Pairwise AwgnFieldProjection.orthogBlocks)
    (hUnit : ∀ i,AwgnFieldProjection.dot (V i) (V i)=1)
    (hConn : ∀ b∈L,AwgnFieldProjection.ConnectedUnitBlock b)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    ∃ S : AwgnFieldProjection.SingularSeed C,
      ∃ g : Nat→Fin (AwgnFieldProjection.countSites (S.head::S.rest)+S.free.length)→Fin C.singularCount→R,
        (∀ i j,RealConverges (fun t=>g t i j) (simplexLimitRow C j (seedIx S i))) ∧
        ∃ N,∀ t,N≤t → ∀ j,finSum (fun i=>g t i j)=0 ∧
          ∀ p,coordinates (fun i=>movingResidual (fun t j=>X t (C.regularOrigins.orderedIx j))
            (fun t=>X t (seedIx S i)) t) (fun i=>g t i j) p=0 := by
  classical
  obtain ⟨S⟩ := C.seed_exists ho (hK.symm ▸ hk)
  have hn : C.singularOrigins.flatten.Nodup :=
    AwgnFieldProjection.origin_flatten_nodup C.singularOrigins hUnit
      (fun b hb=>hConn b (C.singular_whole_subset hb)) (C.split_orthogonality ho).2.1
  have cert j := physical_first_branch_affine_lift C S hL hK ho X hX
    (simplexLimitRow C j) (simplex_limit_row_relation C hn j).1
      (simplex_limit_row_relation C hn j).2
  let g := fun t i j=>Classical.choose (cert j) t i
  have spec j := Classical.choose_spec (cert j)
  refine ⟨S,g,fun i j=>(spec j).1 i,?_⟩
  apply cofinite_all_coordinates
  exact fun j=>(spec j).2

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
