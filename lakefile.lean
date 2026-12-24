import Lake
open Lake DSL

require LemmaScript from ".pdd-kit/vendor/LemmaScript"

package oqr where
  packagesDir := ".pdd-kit/vendor/LemmaScript/.lake/packages"

@[default_target]
lean_lib Decoder where
  srcDir := "src"
  roots := #[
    `«format.def», `«format.proof»,
    `«layout.types», `«layout.def», `«layout.proof»,
    `«luminance.types», `«luminance.def», `«luminance.proof»,
    `«segments.types», `«segments.def», `«segments.proof»,
    `«sample.proof», `«qr-field», `«reed-solomon.proof»,
    `«reed-solomon.locator», `«reed-solomon.forney», `«reed-solomon.recovery»,
    `«reed-solomon.program», `«reed-solomon.refinement», `«reed-solomon.target»
  ]

@[default_target]
lean_lib Examples where
  srcDir := "test"
  roots := #[`«layout.test.types», `«layout.test.def», `«layout.test.proof»]
