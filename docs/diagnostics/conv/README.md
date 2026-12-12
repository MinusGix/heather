# conv: conversion

Codes for two types that should be the same and are not, as the kernel
decides it: it reduces both sides and compares them.

- `conv/mismatch`: the kernel refused a declaration because two types do
  not convert (`NotConvertible`, `HeadMismatch`).
