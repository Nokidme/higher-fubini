-- Pandoc filter: theorem-like and proof divs, Agda code blocks.
local envs = {thm=true, lem=true, prop=true, cor=true, rem=true}

local function strip_leading_strong(blk)
  if blk and blk.t == "Para" and blk.content[1] and blk.content[1].t == "Strong" then
    table.remove(blk.content, 1)
    if blk.content[1] and blk.content[1].t == "Space" then table.remove(blk.content, 1) end
  end
end

local function strip_proof_marks(blocks)
  local first = blocks[1]
  if first and first.t == "Para" and first.content[1] and first.content[1].t == "Emph" then
    table.remove(first.content, 1)
    if first.content[1] and first.content[1].t == "Space" then table.remove(first.content, 1) end
  end
  local last = blocks[#blocks]
  if last and last.t == "Para" then
    local n = #last.content
    if last.content[n] and last.content[n].t == "Str" and last.content[n].text == "∎" then
      table.remove(last.content, n)
      if last.content[n-1] and last.content[n-1].t == "Space" then table.remove(last.content, n-1) end
    end
  end
end

function Div(el)
  local cls = el.classes[1]
  if envs[cls] then
    strip_leading_strong(el.content[1])
    local title = el.attributes["title"]
    local label = el.attributes["label"]
    local open = "\\begin{" .. cls .. "}"
    if title and title ~= "" then open = open .. "[" .. title .. "]" end
    if label then open = open .. "\\label{" .. label .. "}" end
    local out = {pandoc.RawBlock("latex", open)}
    for _, b in ipairs(el.content) do table.insert(out, b) end
    table.insert(out, pandoc.RawBlock("latex", "\\end{" .. cls .. "}"))
    return out
  elseif cls == "proof" then
    strip_proof_marks(el.content)
    local out = {pandoc.RawBlock("latex", "\\begin{proof}")}
    for _, b in ipairs(el.content) do table.insert(out, b) end
    table.insert(out, pandoc.RawBlock("latex", "\\end{proof}"))
    return out
  end
end

function CodeBlock(el)
  return pandoc.RawBlock("latex", "\\begin{agdacode}\n" .. el.text .. "\n\\end{agdacode}")
end

function Code(el)
  return pandoc.RawInline("latex", "\\agda{" .. el.text
    :gsub("\\", "\\textbackslash{}")
    :gsub("([%%#&_{}%$])", "\\%1")
    :gsub("\\textbackslash\\{\\}", "\\textbackslash{}")
    :gsub("~", "\\textasciitilde{}")
    :gsub("%^", "\\textasciicircum{}")
    :gsub("%-", "-\\allowbreak{}")
    :gsub("(%l)(%u)", "%1\\allowbreak{}%2") .. "}")
end
