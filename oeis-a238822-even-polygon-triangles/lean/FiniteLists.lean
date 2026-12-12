import Lean

namespace A238822Even.FiniteLists

def product (l : List α) (r : List β) : List (α×β) :=
  l.flatMap (fun a=>r.map (fun b=>(a,b)))

theorem product_mem {a : α} {b : β} {l : List α} {r : List β} :
    (a,b)∈product l r ↔ a∈l ∧ b∈r := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp he
    cases e
    exact ⟨hu,hv⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem product_length (l : List α) (r : List β) :
    (product l r).length=l.length*r.length := by
  induction l with
  | nil => simp [product]
  | cons z zs ih =>
    simp only [product,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.add_mul,Nat.one_mul]
    change r.length+(product zs r).length=zs.length*r.length+r.length
    rw [ih,Nat.add_comm]

theorem map_nodup {l : List α} {f : α→β} (hl : l.Nodup)
    (inj : ∀ a b,a∈l→b∈l→f a=f b→a=b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_,ih h.2 (fun a b ha hb eq=>inj a b
      (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) eq)⟩
    intro H
    obtain ⟨b,hm,eq⟩ := List.mem_map.mp H
    exact h.1 (inj b a (List.mem_cons_of_mem _ hm) List.mem_cons_self eq ▸ hm)

theorem product_nodup {l : List α} {r : List β} (hl : l.Nodup) (hr : r.Nodup) :
    (product l r).Nodup := by
  change List.Pairwise (fun a b=>a≠b) (l.flatMap (fun a=>r.map (fun b=>(a,b))))
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,hl.imp ?_⟩
  · intro a _
    exact map_nodup hr (fun u v _ _ h=>congrArg Prod.snd h)
  · intro a b ne x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst e)

theorem filter_nodup {l : List α} (hl : l.Nodup) (f : α→Bool) :
    (l.filter f).Nodup := (List.filter_sublist (p := f) (l := l)).nodup hl

theorem equal_length {l r : List α} (hL : l.Nodup) (hR : r.Nodup)
    (hm : ∀ a,a∈l ↔ a∈r) : l.length=r.length :=
  Nat.le_antisymm (hL.length_le_of_subset (fun a h=>(hm a).mp h))
    (hR.length_le_of_subset (fun a h=>(hm a).mpr h))

theorem filter_partition (f : α→Bool) (l : List α) :
    (l.filter f).length+(l.filter (fun a=> !(f a))).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : f a <;> simp [e] <;> omega

theorem append_nodup {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (disj : ∀ a,a∈l→a∉r) : (l++r).Nodup := by
  change List.Pairwise (fun a b=>a≠b) (l++r)
  rw [List.pairwise_append]
  refine ⟨hl,hr,?_⟩
  intro a ha b hb e
  exact disj a ha (e.symm ▸ hb)

end A238822Even.FiniteLists

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
