import AWGNTieSafeSelection

namespace AwgnCompletion

def NoMixedOrientation {a : Type} (P : List (a×a)) : Prop :=
  P.Pairwise (fun e f=>e≠f ∧ e≠(f.2,f.1))

theorem oriented_pair_append {a : Type} (L M : List (a×a))
    (hL : NoMixedOrientation L) (hM : NoMixedOrientation M)
    (cross : ∀ e∈L,∀ f∈M,e≠f ∧ e≠(f.2,f.1)) :
    NoMixedOrientation (L++M) :=
  List.pairwise_append.mpr ⟨hL,hM,cross⟩

theorem within_row_oriented {a : Type} (i : a) (L : List a) (hn : L.Nodup) (hi : i∉L) :
    NoMixedOrientation (L.map (fun j=>(i,j))) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hn
  intro a b ha hb ne
  constructor
  · intro E
    exact ne (congrArg Prod.snd E)
  · intro E
    have H : i=b := congrArg Prod.fst E
    exact hi (by simpa only [H] using hb)

theorem within_oriented_unique {a : Type} (L : List a) (hn : L.Nodup) :
    NoMixedOrientation (withinList L) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons i L ih =>
    obtain ⟨ni,nL⟩ := List.nodup_cons.mp hn
    change NoMixedOrientation (L.map (fun j=>(i,j))++withinList L)
    apply oriented_pair_append _ _ (within_row_oriented i L nL ni) (ih nL)
    intro e he f hf
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
    obtain ⟨f1,f2,_⟩ := within_pair_mem _ _ hf
    rw [←eq]
    constructor
    · intro H
      have J : i=f.1 := congrArg Prod.fst H
      exact ni (by simpa only [J] using f1)
    · intro H
      have J : i=f.2 := congrArg Prod.fst H
      exact ni (by simpa only [J] using f2)

theorem cart_oriented_unique {a : Type} (L M : List a)
    (hL : L.Nodup) (hM : M.Nodup) (dis : ∀ a∈L,∀ b∈M,a≠b) :
    NoMixedOrientation (listCart L M) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons i L ih =>
    obtain ⟨ni,nL⟩ := List.nodup_cons.mp hL
    have niM : i∉M := fun h=>dis i List.mem_cons_self i h rfl
    change NoMixedOrientation (M.map (fun j=>(i,j))++listCart L M)
    apply oriented_pair_append _ _ (within_row_oriented i M hM niM)
      (ih nL (fun a ha=>dis a (List.mem_cons_of_mem _ ha)))
    intro e he f hf
    obtain ⟨j,hj,E⟩ := List.mem_map.mp he
    obtain ⟨f1,f2⟩ := cart_pair_mem L M f hf
    rw [←E]
    constructor
    · intro H
      have J : i=f.1 := congrArg Prod.fst H
      exact ni (by simpa only [J] using f1)
    · intro H
      have J : i=f.2 := congrArg Prod.fst H
      exact niM (by simpa only [J] using f2)

theorem kept_oriented_unique {a : Type} (p q : a) (P Q : List a)
    (hn : ((p::P)++(q::Q)).Nodup) :
    NoMixedOrientation (keptWithMaxima p q P Q) := by
  obtain ⟨hP,hQ,d⟩ := List.nodup_append.mp hn
  have X := within_oriented_unique (p::P) hP
  have Y := within_oriented_unique (q::Q) hQ
  have Z := cart_oriented_unique P Q (List.nodup_cons.mp hP).2 (List.nodup_cons.mp hQ).2
    (fun a ha b hb=>d a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
  have sameGroups : NoMixedOrientation (withinList (p::P)++withinList (q::Q)) := by
    apply oriented_pair_append _ _ X Y
    intro e he f hf
    obtain ⟨e1,e2,_⟩ := within_pair_mem _ _ he
    obtain ⟨f1,f2,_⟩ := within_pair_mem _ _ hf
    exact ⟨fun E=>d _ e1 _ f1 (congrArg Prod.fst E),
      fun E=>d _ e1 _ f2 (congrArg Prod.fst E)⟩
  apply oriented_pair_append _ _ sameGroups Z
  intro e he f hf
  obtain ⟨f1,f2⟩ := cart_pair_mem P Q f hf
  have a := List.mem_cons_of_mem p f1
  have b := List.mem_cons_of_mem q f2
  rcases List.mem_append.mp he with H|H
  · obtain ⟨e1,e2,_⟩ := within_pair_mem _ _ H
    exact ⟨fun E=>d _ e2 _ b (congrArg Prod.snd E),
      fun E=>d _ e1 _ b (congrArg Prod.fst E)⟩
  · obtain ⟨e1,e2,_⟩ := within_pair_mem _ _ H
    exact ⟨fun E=>d _ a _ e1 (congrArg Prod.fst E).symm,
      fun E=>d _ a _ e2 (congrArg Prod.snd E).symm⟩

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
