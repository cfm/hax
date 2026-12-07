module
public import CoreModels.MissingAeneas
public import CoreModels.Alloc.Funs
public import CoreModels.Spec.Core.Array

@[expose] public section

namespace CoreModels

open Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM ScalarElab
set_option linter.deprecated.syntax false

/-! # Specs for `alloc::vec::Vec`

`Vec T` is `rust_primitives.sequence.Seq T`, which is `Slice T`, so the specs state their results
through `Slice.val`. The specs that clone elements are stated once for any element type whose
`clone` returns its argument, then specialized to the integer types. -/

/-! ## `new`, `with_capacity` and `len` -/

@[spec] theorem alloc.vec.Vec.new_spec (T : Type) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.new T ⦃ ⇓ r => ⌜ r.val = [] ⌝ ⦄ := by
  mvcgen [alloc.vec.Vec.new] <;> simp [Slice.new_val]

/-- The capacity is not modelled. -/
@[spec] theorem alloc.vec.Vec.with_capacity_spec (T : Type) (c : Std.Usize) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.with_capacity T c ⦃ ⇓ r => ⌜ r.val = [] ⌝ ⦄ := by
  mvcgen [alloc.vec.Vec.with_capacity]

@[spec] theorem alloc.vec.Vec.len_spec {T : Type} (v : alloc.vec.Vec T) :
    ⦃ ⌜ True ⌝ ⦄ alloc.vec.Vec.len v ⦃ ⇓ r => ⌜ r.val = v.val.length ⌝ ⦄ := by
  mvcgen [alloc.vec.Vec.len] <;> simp

/-! ## `extend_from_slice` -/

/-- With an identity `clone`, `seq_extend` appends `src`. -/
theorem rust_primitives.sequence.seq_extend_spec {T : Type} (inst : core.clone.Clone T)
    (hclone : ∀ y, ⦃ ⌜ True ⌝ ⦄ inst.clone y ⦃ ⇓ r => ⌜ r = y ⌝ ⦄)
    (s : rust_primitives.sequence.Seq T) (src : Slice T)
    (hlen : s.val.length + src.val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    rust_primitives.sequence.seq_extend inst s src
    ⦃ ⇓ r => ⌜ r.val = s.val ++ src.val ⌝ ⦄ := by
  obtain ⟨_, hmap, rfl⟩ :=
    triple_iff_exists_ok.1 (core.clone.Clone.mapM_clone_spec inst hclone src.val)
  unfold rust_primitives.sequence.seq_extend
  simp only [hmap, RustM.match.ok]
  mvcgen
  · -- The combined sequence fits in a `usize`.
    exact RustM.ok_spec (by simp [PostCond.ok, Slice.from_val]) trivial
  · rename_i hfit
    exact absurd (by simpa using hlen) hfit

/-- With an identity `clone`, `extend_from_slice` appends `other`. -/
theorem alloc.vec.Vec.extend_from_slice_spec {T : Type} (inst : core.clone.Clone T)
    (hclone : ∀ y, ⦃ ⌜ True ⌝ ⦄ inst.clone y ⦃ ⇓ r => ⌜ r = y ⌝ ⦄)
    (v : alloc.vec.Vec T) (other : Slice T)
    (hlen : v.val.length + other.val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.extend_from_slice inst v other
    ⦃ ⇓ r => ⌜ r.val = v.val ++ other.val ⌝ ⦄ := by
  have h := rust_primitives.sequence.seq_extend_spec inst hclone v other hlen
  mvcgen [alloc.vec.Vec.extend_from_slice, -rust_primitives.sequence.seq_extend, h]

uscalar @[spec] theorem alloc.vec.Vec.«%S».extend_from_slice_spec
    (v : alloc.vec.Vec «%S») (other : Slice «%S»)
    (hlen : v.val.length + other.val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.extend_from_slice core.«%S».Insts.CoreCloneClone v other
    ⦃ ⇓ r => ⌜ r.val = v.val ++ other.val ⌝ ⦄ :=
  alloc.vec.Vec.extend_from_slice_spec _
    (fun _ => by mvcgen [core.«%S».Insts.CoreCloneClone.clone]) v other hlen

iscalar @[spec] theorem alloc.vec.Vec.«%S».extend_from_slice_spec
    (v : alloc.vec.Vec «%S») (other : Slice «%S»)
    (hlen : v.val.length + other.val.length ≤ Usize.max) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.extend_from_slice core.«%S».Insts.CoreCloneClone v other
    ⦃ ⇓ r => ⌜ r.val = v.val ++ other.val ⌝ ⦄ :=
  alloc.vec.Vec.extend_from_slice_spec _
    (fun _ => by mvcgen [core.«%S».Insts.CoreCloneClone.clone]) v other hlen

/-! ## `resize`

One statement covers both directions: growing appends copies of `value`, and shrinking keeps the
first `new_size` elements, where `new_size - len` is `0`. -/

/-- With an identity `clone`, `resize` truncates to `new_size` or pads with `value`. -/
theorem alloc.vec.Vec.resize_spec {T : Type} (inst : core.clone.Clone T)
    (hclone : ∀ y, ⦃ ⌜ True ⌝ ⦄ inst.clone y ⦃ ⇓ r => ⌜ r = y ⌝ ⦄)
    (v : alloc.vec.Vec T) (new_size : Std.Usize) (value : T) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.resize inst v new_size value
    ⦃ ⇓ r => ⌜ r.val = v.val.take new_size.val
                        ++ List.replicate (new_size.val - v.val.length) value ⌝ ⦄ := by
  have hseq := fun n => rust_primitives.sequence.seq_create_spec inst hclone value n
  mvcgen [alloc.vec.Vec.resize, -rust_primitives.sequence.seq_create, hseq,
    rust_primitives.sequence.seq_concat, rust_primitives.sequence.seq_drain]
  -- `zetaDelta` unfolds the `drained`/`remaining` lets that `seq_drain` introduces.
  all_goals
    simp_all (config := { zetaDelta := true }) [Slice.from_val, Slice.new_val, Slice.len_val,
      Slice.length, List.take_of_length_le, List.drop_of_length_le]
  all_goals scalar_tac

uscalar @[spec] theorem alloc.vec.Vec.«%S».resize_spec
    (v : alloc.vec.Vec «%S») (new_size : Std.Usize) (value : «%S») :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.resize core.«%S».Insts.CoreCloneClone v new_size value
    ⦃ ⇓ r => ⌜ r.val = v.val.take new_size.val
                        ++ List.replicate (new_size.val - v.val.length) value ⌝ ⦄ :=
  alloc.vec.Vec.resize_spec _
    (fun _ => by mvcgen [core.«%S».Insts.CoreCloneClone.clone]) v new_size value

iscalar @[spec] theorem alloc.vec.Vec.«%S».resize_spec
    (v : alloc.vec.Vec «%S») (new_size : Std.Usize) (value : «%S») :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.resize core.«%S».Insts.CoreCloneClone v new_size value
    ⦃ ⇓ r => ⌜ r.val = v.val.take new_size.val
                        ++ List.replicate (new_size.val - v.val.length) value ⌝ ⦄ :=
  alloc.vec.Vec.resize_spec _
    (fun _ => by mvcgen [core.«%S».Insts.CoreCloneClone.clone]) v new_size value

/-! ## Indexing by ranges

`Vec<T>` derefs to `[T]`, so these reduce to the slice specs in `CoreModels.Spec.Core.Slice`.

The deref returns `ok v` with `v : Vec T` standing for a `Slice T`. `Vec` and `Seq` are plain
definitions, so neither `simp` nor `mvcgen` sees through them at reducible transparency; make them
reducible in this section. -/

section
set_option allowUnsafeReducibility true in
attribute [local reducible] rust_primitives.sequence.Seq alloc.vec.Vec

/-- `v[i]`. -/
@[spec]
theorem alloc.vec.Vec.Insts.CoreOpsIndexIndex.Usize.index_spec
    {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (h : i.val < v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i
    ⦃ ⇓ x => ⌜ x = v.val[i.val] ⌝ ⦄ := by
  have hs := core.Slice.Insts.CoreOpsIndexIndex.Usize.index_spec (T := T) v i h
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok, bind_tc_ok]
  exact hs

/-- `v[..end]`. -/
@[spec]
theorem alloc.vec.Vec.Insts.CoreOpsIndexIndex.RangeToUsize.index_spec
    {T : Type} (v : alloc.vec.Vec T) (r : core.ops.range.RangeTo Std.Usize)
    (h : r.end.val ≤ v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v r
    ⦃ ⇓ r' => ⌜ r'.val = v.val.slice 0 r.end.val ∧ r'.val.length = r.end.val ⌝ ⦄ := by
  have hs := core.Slice.Insts.CoreOpsIndexIndex.RangeToUsize.index_spec (T := T) v r h
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok, bind_tc_ok]
  exact hs

/-- `v[start..end]`. -/
@[spec]
theorem alloc.vec.Vec.Insts.CoreOpsIndexIndex.RangeUsize.index_spec
    {T : Type} (v : alloc.vec.Vec T) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ v.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) v r
    ⦃ ⇓ r' => ⌜ r'.val = v.val.slice r.start.val r.end.val ∧
                r.start.val + r'.val.length = r.end.val ⌝ ⦄ := by
  have hs := core.Slice.Insts.CoreOpsIndexIndex.RangeUsize.index_spec (T := T) v r h0 h1
  simp only [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref, alloc.vec.Vec.as_slice,
    rust_primitives.sequence.seq_to_slice, bind_ok, bind_tc_ok]
  exact hs

end

end CoreModels
