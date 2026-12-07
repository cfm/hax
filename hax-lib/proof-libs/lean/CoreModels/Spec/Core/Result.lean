module
public import CoreModels.MissingAeneas
public import CoreModels.Core.Funs

@[expose] public section

namespace CoreModels

open Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM

/-! # Specs for `core::result::Result`

The queries are plain matches that return `ok`, so `mvcgen` can unfold them. -/

attribute [spec]
  core.result.Result.ok
  core.result.Result.err
  core.result.Result.is_ok
  core.result.Result.is_err

end CoreModels
