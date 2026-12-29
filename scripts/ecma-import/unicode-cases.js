// Preserve arbitrary UTF-16 in the interchange format, including lone surrogates.
function unicodeCase({units, web, sweep}) {
  if (sweep) {
    let singles = 0, pairs = 0;
    for (let n = 0; n <= 0x10ffff; n++) {
      const single = n <= 0xffff;
      const a = single ? n : 0xd800 + ((n - 0x10000) >> 10);
      const b = 0xdc00 + (n & 1023);
      const text = single ? String.fromCharCode(a) : String.fromCharCode(a, b);
      const valid = n < 0xd800 || n >= 0xe000;
      if (text.isWellFormed() !== valid || text.toWellFormed() !== (valid ? text : "\ufffd") ||
          text.codePointAt(0) !== n || text.codePointAt(1) !== (single ? undefined : b) ||
          String.fromCodePoint(n) !== text) {
        throw new Error("Failed at code point U+" + n.toString(16));
      }
      if (single) singles++;
      else pairs++;
    }
    return [singles, pairs];
  }

  const input = String.fromCharCode(...units);
  const points = Array.from(input, ch => ch.codePointAt(0));
  let result;
  if (web) {
    const params = new URLSearchParams();
    params.append(input, input);
    result = params.keys().next().value;
    const bytes = new TextEncoder().encode(input);
    // Preserve an actual initial U+FEFF, and reject invalid UTF-8.
    const decoded = new TextDecoder("utf-8", {ignoreBOM: true, fatal: true}).decode(bytes);
    if (params.get(result) !== result || decoded !== result) {
      throw new Error("USVString conversions disagree on " + JSON.stringify(units));
    }
  } else {
    result = input.toWellFormed();
  }
  const output = [];
  for (let i = 0; i < result.length; i++) output.push(result.charCodeAt(i));
  return [input.isWellFormed(), points, output];
}
