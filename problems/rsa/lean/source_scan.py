"""Mask Lean comments and quoted text for source inventory, retaining line numbers.

This lexical check supplements Lean compilation and dependency auditing; it is
not a Lean parser or a substitute for the kernel's checks.
"""


def clean_source(text):
    output, index, depth = [], 0, 0
    in_string = False
    while index < len(text):
        char = text[index]
        if depth:
            if text.startswith("/-", index):
                depth += 1
                output.extend("  ")
                index += 2
            elif text.startswith("-/", index):
                depth -= 1
                output.extend("  ")
                index += 2
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
        elif in_string:
            if char == "\\" and index + 1 < len(text):
                output.extend("\n" if c == "\n" else " " for c in text[index:index + 2])
                index += 2
            elif char == '"':
                in_string = False
                output.append(" ")
                index += 1
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
        elif text.startswith("/-", index):
            depth = 1
            output.extend("  ")
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            if end < 0:
                end = len(text)
            output.extend(" " * (end - index))
            index = end
        elif char == "'" and index + 2 < len(text) and text[index + 2] == "'":
            output.extend("   ")
            index += 3
        elif (char == "'" and index + 3 < len(text) and text[index + 1] == "\\"
              and text[index + 3] == "'"):
            output.extend("    ")
            index += 4
        elif char == '"':
            in_string = True
            output.append(" ")
            index += 1
        else:
            output.append(char)
            index += 1
    if depth or in_string:
        raise ValueError("Unterminated Lean comment or quoted text")
    return "".join(output)
