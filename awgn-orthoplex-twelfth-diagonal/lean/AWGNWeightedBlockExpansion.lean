import AWGNBlockSitePairs

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_swap dot coordinates dot_coordinates dot_comm)
local notation "R" => RatCompletion

theorem cart_map_projection {a b c d : Type} (L : List a) (M : List b) (f : a→c) (g : b→d) :
    (listCart L M).map (fun e=>(f e.1,g e.2))=listCart (L.map f) (M.map g) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change (M.map (fun j=>(i,j))++listCart L M).map _ =
      (M.map g).map (fun j=>(f i,j))++listCart (L.map f) (M.map g)
    simp only [List.map_append,ih,List.map_map,Function.comp_def]

theorem cart_fold_sum {a b : Type} (L : List a) (M : List b) (f : a→b→R) :
    ((listCart L M).map (fun e=>f e.1 e.2)).foldr (·+·) 0 =
      (L.map (fun a=>(M.map (f a)).foldr (·+·) 0)).foldr (·+·) 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change ((M.map (fun j=>(i,j))++listCart L M).map _).foldr (·+·) 0=_
    simp only [List.map_append,fold_add_append_real,List.map_map,Function.comp_def,List.map_cons,List.foldr_cons,ih]

theorem cart_fin_sum {a b : Type} {n m : Nat} (x : Fin n→a) (y : Fin m→b) (f : a→b→R) :
    ((listCart (List.ofFn x) (List.ofFn y)).map (fun e=>f e.1 e.2)).foldr (·+·) 0=
      finSum (fun i=>finSum (fun j=>f (x i) (y j))) := by
  rw [cart_fold_sum,List.map_ofFn]
  have E : (fun i : Fin n=>((List.ofFn y).map (f (x i))).foldr (·+·) 0) =
      (fun i : Fin n=>finSum (fun j=>f (x i) (y j))) := by
    funext i
    rw [List.map_ofFn]
    rfl
  change (List.ofFn (fun i : Fin n=>((List.ofFn y).map (f (x i))).foldr (·+·) 0)).foldr (·+·) 0=_
  rw [E]
  rfl

theorem weighted_cross_dot_equals_centroid {m n d : Nat}
    (x : Fin m→Fin d→R) (y : Fin n→Fin d→R) (a : Fin m→R) (b : Fin n→R) (s : R) :
    finSum (fun i=>finSum (fun j=>a i*b j*(s*dot (x i) (y j))))=
      s*dot (coordinates x a) (coordinates y b) := by
  have H : ∀ i,finSum (fun j=>a i*b j*(s*dot (x i) (y j))) =
      (s*a i)*dot (x i) (coordinates y b) := by
    intro i
    rw [dot_coordinates,←finSum_scale]
    congr
    funext j
    grind
  simp only [H]
  have J : (fun i=>(s*a i)*dot (x i) (coordinates y b)) =
      (fun i=>s*(a i*dot (coordinates y b) (x i))) := by
    funext i
    rw [dot_comm (x i)]
    grind
  rw [J,finSum_scale,dot_comm (coordinates x a),dot_coordinates]

structure WeightedSiteTerm (m : Nat) where
  sites : Fin m×Fin m
  term : AwgnSphere.Term

noncomputable def blockSiteTerms {m : Nat} (A B : CentroidBlock m)
    (wA : Fin (A.n+1)→R) (wB : Fin (B.n+1)→R)
    (score value : Fin m→Fin m→R) : List (WeightedSiteTerm m) :=
  (listCart (List.ofFn (fun i=>(A.ix i,wA i))) (List.ofFn (fun j=>(B.ix j,wB j)))).map
    (fun pair=>⟨(pair.1.1,pair.2.1),⟨pair.1.2*pair.2.2,
      score pair.1.1 pair.2.1,value pair.1.1 pair.2.1⟩⟩)

theorem block_site_terms_support {m : Nat} (A B : CentroidBlock m) (wA wB)
    (s v : Fin m→Fin m→R) :
    (blockSiteTerms A B wA wB s v).map WeightedSiteTerm.sites=sitePairs A B := by
  unfold blockSiteTerms sitePairs
  rw [List.map_map,Function.comp_def]
  have E : (fun p : (Fin m×R)×(Fin m×R) =>
      (WeightedSiteTerm.mk (p.1.1,p.2.1) ⟨p.1.2*p.2.2,s p.1.1 p.2.1,v p.1.1 p.2.1⟩).sites)
      = (fun p=>(p.1.1,p.2.1)) := rfl
  rw [E,cart_map_projection,List.map_ofFn,List.map_ofFn]
  rfl

theorem block_site_terms_fold {m : Nat} (A B : CentroidBlock m)
    (wA : Fin (A.n+1)→R) (wB : Fin (B.n+1)→R) (s v : Fin m→Fin m→R)
    (f : WeightedSiteTerm m→R) :
    ((blockSiteTerms A B wA wB s v).map f).foldr (·+·) 0=
      finSum (fun i : Fin (A.n+1)=>finSum (fun j : Fin (B.n+1)=>
        f ⟨(A.ix i,B.ix j),⟨wA i*wB j,s (A.ix i) (B.ix j),v (A.ix i) (B.ix j)⟩⟩)) := by
  unfold blockSiteTerms
  rw [List.map_map,Function.comp_def]
  exact cart_fin_sum (fun i=>(A.ix i,wA i)) (fun j=>(B.ix j,wB j))
    (fun a b=>f ⟨(a.1,b.1),⟨a.2*b.2,s a.1 b.1,v a.1 b.1⟩⟩)

theorem block_site_terms_expand_member {m : Nat} (A B : CentroidBlock m)
    (wA : Fin (A.n+1)→R) (wB : Fin (B.n+1)→R) (s v : Fin m→Fin m→R)
    (e : WeightedSiteTerm m) (he : e∈blockSiteTerms A B wA wB s v) :
    ∃ i j,e=⟨(A.ix i,B.ix j),⟨wA i*wB j,s (A.ix i) (B.ix j),v (A.ix i) (B.ix j)⟩⟩ := by
  obtain ⟨p,hp,E⟩ := List.mem_map.mp he
  obtain ⟨h1,h2⟩ := cart_pair_mem _ _ p hp
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h1
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp h2
  refine ⟨i,j,?_⟩
  rw [←E,show p=((A.ix i,wA i),(B.ix j,wB j)) from Prod.ext hi.symm hj.symm]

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
