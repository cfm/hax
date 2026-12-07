module
public import CoreModels.MissingAeneas
public import CoreModels.Core.Funs
public import CoreModels.Spec.Core.Iter

@[expose] public section

namespace CoreModels

open Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM

set_option linter.deprecated.syntax false

attribute [spec]
  CoreModels.core.slice.Slice.len

@[spec]
theorem core.Shared0Slice.Insts.CoreOpsIndexIndexRangeUsizeSlice.index_spec
    {T : Type} (s : Slice T) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start.val ≤ r.end.val)
    (h1 : r.end.val ≤ s.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Shared0Slice.Insts.CoreOpsIndexIndexRangeUsizeSlice.index s r
    ⦃ ⇓ r' => ⌜ r'.val = s.val.slice r.start.val r.end.val ∧
                r.start.val + r'.val.length = r.end.val ⌝ ⦄ := by
  mvcgen [core.Shared0Slice.Insts.CoreOpsIndexIndexRangeUsizeSlice.index,
    rust_primitives.slice.slice_slice, -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
    <;> grind

/-- `s[start..end]`, through `impl Index<I> for [T]` with `I = Range<usize>`. -/
@[spec]
theorem core.Slice.Insts.CoreOpsIndexIndex.RangeUsize.index_spec
    {T : Type} (s : Slice T) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start.val ≤ r.end.val)
    (h1 : r.end.val ≤ s.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s r
    ⦃ ⇓ r' => ⌜ r'.val = s.val.slice r.start.val r.end.val ∧
                r.start.val + r'.val.length = r.end.val ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
    <;> grind

/-- `s[..end]`, through `impl Index<I> for [T]` with `I = RangeTo<usize>`. -/
@[spec]
theorem core.Slice.Insts.CoreOpsIndexIndex.RangeToUsize.index_spec
    {T : Type} (s : Slice T) (r : core.ops.range.RangeTo Std.Usize)
    (h : r.end.val ≤ s.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s r
    ⦃ ⇓ r' => ⌜ r'.val = s.val.slice 0 r.end.val ∧ r'.val.length = r.end.val ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
    <;> grind

/-- `s[..]`, through `impl Index<I> for [T]` with `I = RangeFull`. -/
@[spec]
theorem core.Slice.Insts.CoreOpsIndexIndex.RangeFull.index_spec
    {T : Type} (s : Slice T) (r : core.ops.range.RangeFull) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice T) s r
    ⦃ ⇓ r' => ⌜ r' = s ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFull.Insts.CoreSliceIndexSliceIndexSliceSlice.get]

/-- `s[i]`, through `impl Index<I> for [T]` with `I = usize`. -/
@[spec]
theorem core.Slice.Insts.CoreOpsIndexIndex.Usize.index_spec
    {T : Type} (s : Slice T) (i : Std.Usize) (h : i.val < s.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreOpsIndexIndex.index (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i
    ⦃ ⇓ x => ⌜ x = s.val[i.val] ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get]
    <;> grind

/-! ## `==` on slices of integers

`<[T] as PartialEq<[U]>>::eq` compares the lengths, then loops over every index and keeps a flag
(it does not stop at the first difference). -/

/-- Two prefixes one element longer are equal iff the shorter prefixes and the next elements are. -/
theorem List.take_succ_eq_take_succ_iff {α : Type} (a b : List α) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) :
    a.take (i + 1) = b.take (i + 1) ↔ a.take i = b.take i ∧ a[i] = b[i] := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb]
  simp only [Option.toList_some]
  constructor
  · intro h
    have hl : (a.take i).length = (b.take i).length := by simp only [List.length_take]; omega
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

open ScalarElab in
uscalar theorem «%S».Slice.eq_loop_spec (a b : Slice «%S»)
    (it : core.ops.range.Range Std.Usize) (res : Bool)
    (hlen : a.val.length = b.val.length)
    (hend : it.end.val = a.val.length) (hstart : it.start.val ≤ a.val.length)
    (hres : res = (a.val.take it.start.val == b.val.take it.start.val)) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop core.«%S».Insts.CoreCmpPartialEq'S it a b res
    ⦃ ⇓ r => ⌜ r = (a.val == b.val) ⌝ ⦄ := by
  unfold core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop
  -- Invariant: the flag says whether the prefixes compared so far are equal.
  -- Measure: the number of indices left.
  apply loop_spec
    (inv := fun s : core.ops.range.Range Std.Usize × Bool =>
      s.1.end = it.end ∧ s.1.start.val ≤ a.val.length ∧
      s.2 = (a.val.take s.1.start.val == b.val.take s.1.start.val))
    (rel := (· < ·)) (termination := fun s => a.val.length - s.1.start.val)
    (hwf := Nat.lt_wfRel.wf)
  · exact ⟨rfl, hstart, hres⟩
  · rintro ⟨it', res'⟩ ⟨hend', hstart', hres'⟩
    mvcgen [core.Slice.Insts.CoreCmpPartialEqSlice.eq_loop.body,
      core.«%S».Insts.CoreCmpPartialEq'S]
    all_goals try simp_all
    all_goals grind [List.take_succ_eq_take_succ_iff, List.take_of_length_le]

open ScalarElab in
uscalar @[spec] theorem «%S».Slice.eq_spec (a b : Slice «%S») :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreCmpPartialEqSlice.eq core.«%S».Insts.CoreCmpPartialEq'S a b
    ⦃ ⇓ r => ⌜ r = (a.val == b.val) ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreCmpPartialEqSlice.eq, -loop_spec, «%S».Slice.eq_loop_spec]
  all_goals try simp_all
  -- Different lengths: the slices differ.
  all_goals exact fun h => ‹¬ _› (congrArg List.length h)

end CoreModels
