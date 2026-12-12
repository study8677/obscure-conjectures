import OppositeRadii
import RawCount

namespace A238822Even
open FiniteLists

def skipped (k : Nat) : List Nat := List.range k ++ List.range' (k+1) k

theorem skipped_mem {k i : Nat} : i∈skipped k ↔ i≤2*k ∧ i≠k := by
  simp only [skipped,List.mem_append,List.mem_range,List.mem_range',Nat.one_mul]
  constructor
  · rintro (small|⟨j,jB,rfl⟩)
    · omega
    · omega
  · rintro ⟨hb,he⟩
    by_cases h : i<k
    · exact Or.inl h
    · exact Or.inr ⟨i-(k+1),by omega,by omega⟩

theorem skipped_nodup (k : Nat) : (skipped k).Nodup := by
  apply append_nodup List.nodup_range (List.nodup_range' 1)
  intro i ha hb
  have A := List.mem_range.mp ha
  obtain ⟨j,_,e⟩ := List.mem_range'.mp hb
  omega

def tagged (j : Fin 3) (xs : List Nat) : List (Fin 3×Nat) :=
  xs.map (fun i => (j,i))

theorem tagged_mem {a b : Fin 3} {i : Nat} {xs : List Nat} :
    (a,i)∈tagged b xs ↔ a=b ∧ i∈xs := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    change (b,u)=(a,i) at e
    cases e
    exact ⟨rfl,hu⟩
  · rintro ⟨rfl,hi⟩
    exact List.mem_map.mpr ⟨i,hi,rfl⟩

theorem tagged_nodup {j : Fin 3} {l : List Nat} (hl : l.Nodup) :
    (tagged j l).Nodup :=
  map_nodup hl (fun _ _ _ _ h=>congrArg Prod.snd h)

def oppositeParams (k : Nat) : List (Fin 3×Nat) :=
  (tagged 0 (List.range (2*k+1)) ++ tagged 1 (skipped k)) ++ tagged 2 (skipped k)

theorem opposite_params_mem {k i : Nat} {j : Fin 3} :
    (j,i)∈oppositeParams k ↔ i≤2*k ∧ (j≠0→i≠k) := by
  rcases (by decide : ∀ j : Fin 3,j=0∨j=1∨j=2) j with rfl|rfl|rfl <;>
    simp [oppositeParams,tagged_mem,skipped_mem,List.mem_range] <;> omega

theorem opposite_params_nodup (k : Nat) : (oppositeParams k).Nodup := by
  apply append_nodup (append_nodup (tagged_nodup List.nodup_range)
    (tagged_nodup (skipped_nodup k)) _) (tagged_nodup (skipped_nodup k))
  · rintro ⟨j,i⟩ h01 h2
    have c := (tagged_mem.mp h2).1
    rcases List.mem_append.mp h01 with h0|h1
    · exact (by decide : (0:Fin 3)≠2) ((tagged_mem.mp h0).1.symm.trans c)
    · exact (by decide : (1:Fin 3)≠2) ((tagged_mem.mp h1).1.symm.trans c)
  · rintro ⟨j,i⟩ h0 h1
    have a := (tagged_mem.mp h0).1
    have b := (tagged_mem.mp h1).1
    exact (by decide : (0:Fin 3)≠1) (a.symm.trans b)

def oppositeRadii (k : Nat) : List Triple := (oppositeParams k).map (fun p=>opp k p.1 p.2)

theorem opposite_length (k : Nat) : (oppositeRadii k).length=6*k+1 := by
  simp only [oppositeRadii,oppositeParams,tagged,skipped,List.length_map,List.length_append,
    List.length_range,List.length_range']
  omega

theorem opposite_nodup (k : Nat) : (oppositeRadii k).Nodup := by
  apply map_nodup (opposite_params_nodup k)
  rintro ⟨a,i⟩ ⟨b,j⟩ ha hb e
  have A := opposite_params_mem.mp ha
  have B := opposite_params_mem.mp hb
  have H := opposite_injective A.1 B.1 A.2 B.2 e
  exact Prod.ext H.1 H.2

theorem opposite_mem {k : Nat} {r : Triple} (hk : 0<k) :
    r∈oppositeRadii k ↔ r∈rawRadii (2*k) ∧ Opposite k r := by
  constructor
  · intro hm
    obtain ⟨⟨tag,i⟩,h,e⟩ := List.mem_map.mp hm
    change opp k tag i=r at e
    have S := opposite_sound hk (opposite_params_mem.mp h).1 tag
    exact e ▸ ⟨raw_radii_mem.mpr ⟨S.1,S.2.1,S.2.2.1⟩,S.2.2.2⟩
  · rintro ⟨hm,h⟩
    have B := raw_radii_mem.mp hm
    obtain ⟨tag,i,hi,he,e⟩ := opposite_complete B.2.1 B.2.2 h
    exact List.mem_map.mpr ⟨(tag,i),opposite_params_mem.mpr ⟨hi,he⟩,e⟩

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
