import PairSums
import FiniteLists

namespace A238822Even
open FiniteLists

def box (n : Nat) : List Triple :=
  let r := List.range' n (n+1)
  product r (product r r)

def corners (n : Nat) : List Triple :=
  [(n,2*n,n),(n,n,2*n),(2*n,n,n),(2*n,n,2*n),(2*n,2*n,n),(n,2*n,2*n)]

def goodBox (n : Nat) : List Triple := (box n).filter (fun p=> !(corners n).contains p)
def rawRadii (n : Nat) : List Triple := (goodBox n).map radii

theorem box_mem {n : Nat} {p : Triple} : p∈box n ↔ Bounds n p := by
  have r (x : Nat) : x∈List.range' n (n+1) ↔ n≤x ∧ x≤2*n := by
    rw [List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨i,h,rfl⟩
      omega
    · rintro ⟨h,h'⟩
      exact ⟨x-n,by omega,by omega⟩
  rcases p with ⟨a,b,c⟩
  simp only [box,product_mem,r,Bounds]
  omega

theorem box_length (n : Nat) : (box n).length=(n+1)^3 := by
  simp only [box,product_length,List.length_range',Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  rw [Nat.mul_assoc]

theorem box_nodup (n : Nat) : (box n).Nodup :=
  product_nodup (List.nodup_range' 1) (product_nodup (List.nodup_range' 1) (List.nodup_range' 1))

theorem corner_mem {n : Nat} {p : Triple} : p∈corners n ↔ Corner n p := by
  simp only [corners,Corner,List.mem_cons,List.not_mem_nil,or_false]

theorem corners_nodup {n : Nat} (hn : 0<n) : (corners n).Nodup := by
  let scale : Triple → Triple := fun p=>(p.1*n,p.2.1*n,p.2.2*n)
  have e : corners n=(corners 1).map scale := by simp [corners,scale]
  rw [e]
  apply map_nodup (by decide : (corners 1).Nodup)
  intro a b _ _ H
  exact Prod.ext (Nat.mul_right_cancel hn (congrArg Prod.fst H))
    (Prod.ext (Nat.mul_right_cancel hn (congrArg (fun p : Triple=>p.2.1) H))
      (Nat.mul_right_cancel hn (congrArg (fun p : Triple=>p.2.2) H)))

theorem corner_in_box {n : Nat} {p : Triple} (h : p∈corners n) : p∈box n := by
  apply box_mem.mpr
  have H := corner_mem.mp h
  unfold Corner at H
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Bounds] <;> omega

theorem good_box_length {n : Nat} (hn : 0<n) : (goodBox n).length=(n+1)^3-6 := by
  have E := filter_partition (fun p=>(corners n).contains p) (box n)
  have h : ((box n).filter (fun p=>(corners n).contains p)).length=(corners n).length := by
    apply equal_length (filter_nodup (box_nodup n) _) (corners_nodup hn)
    intro p
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h=>h.2,fun h=>⟨corner_in_box h,h⟩⟩
  rw [h,box_length] at E
  change 6+(goodBox n).length=(n+1)^3 at E
  omega

theorem good_box_mem {n : Nat} {p : Triple} :
    p∈goodBox n ↔ Bounds n p ∧ ¬Corner n p := by
  simp [goodBox,box_mem,corner_mem]

theorem raw_radii_mem {n : Nat} {r : Triple} :
    r∈rawRadii n ↔ Proper n r ∧ PairBounds n r ∧ SameParity r := by
  constructor
  · intro h
    obtain ⟨p,hm,eq⟩ := List.mem_map.mp h
    have H := good_box_mem.mp hm
    have f := preimage_box H.1
    have pp : Proper n (radii p) := by
      apply Classical.byContradiction
      intro hbad
      exact H.2 ((improper_iff_corner H.1).mp hbad)
    exact eq ▸ ⟨pp,f.1,f.2.1⟩
  · rintro ⟨pr,pb,par⟩
    have H := image_box pb par
    apply List.mem_map.mpr
    refine ⟨pairSums r,good_box_mem.mpr ⟨H.1,?_⟩,H.2⟩
    intro hbad
    have e := (improper_iff_corner H.1).mpr hbad
    exact e (H.2.symm ▸ pr)

theorem raw_radii_nodup (n : Nat) : (rawRadii n).Nodup := by
  apply map_nodup (filter_nodup (box_nodup n) _)
  intro a b ha hb e
  have ea := (preimage_box (good_box_mem.mp ha).1).2.2
  have eb := (preimage_box (good_box_mem.mp hb).1).2.2
  exact ea.symm.trans ((congrArg pairSums e).trans eb)

theorem raw_radii_length {n : Nat} (hn : 0<n) : (rawRadii n).length=(n+1)^3-6 := by
  rw [rawRadii,List.length_map,good_box_length hn]

end A238822Even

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
