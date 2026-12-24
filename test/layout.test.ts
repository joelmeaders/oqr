import assert from "node:assert/strict";
import { test } from "node:test";
import { interleavedIndex, masked } from "../src/layout.ts";

// pdd_spot: Mask 4 changes across the first rectangle's right and bottom edges.
//@ ensures \result
export function maskEdges(): boolean {
  return masked(2, 1, 4) && !masked(3, 1, 4) && !masked(2, 2, 4) && masked(3, 2, 4);
}

// pdd_refute: wrong_mask_edges
//@ skip
//@ ensures !\result
export function wrongMaskEdges(): boolean {
  return masked(2, 1, 4) && !masked(3, 1, 4) && !masked(2, 2, 4) && masked(3, 2, 4);
}

// pdd_spot: Version 5-Q has two 15-byte and two 16-byte data blocks before parity.
//@ ensures \result
export function extraColumn(): boolean {
  return interleavedIndex(3, 14, 4, 2, 15) === 59 &&
    interleavedIndex(2, 15, 4, 2, 15) === 60 &&
    interleavedIndex(0, 15, 4, 2, 15) === 62 &&
    interleavedIndex(2, 16, 4, 2, 15) === 64;
}

// pdd_refute: wrong_extra_column
//@ skip
//@ ensures !\result
export function wrongExtraColumn(): boolean {
  return interleavedIndex(3, 14, 4, 2, 15) === 59 &&
    interleavedIndex(2, 15, 4, 2, 15) === 60 &&
    interleavedIndex(0, 15, 4, 2, 15) === 62 &&
    interleavedIndex(2, 16, 4, 2, 15) === 64;
}

test("mask 4 alternates rectangles three columns wide and two rows high", () => assert.ok(maskEdges()));
test("version 5-Q interleaves extra data bytes before any parity", () => assert.ok(extraColumn()));
